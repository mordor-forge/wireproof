//! The [`LeanVerifier`] trait, the `lean` / `lake env lean` subprocess driver
//! and a deterministic mock.
//!
//! Every implementation checks the statement lock *first*; a tampered source
//! never reaches Lean. The subprocess driver then compiles the source with an
//! appended, verifier-owned `#print axioms` audit and only passes when every
//! locked theorem depends on nothing beyond `propext`, `Classical.choice` and
//! `Quot.sound`.

use std::collections::{BTreeMap, VecDeque};
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use wireproof_core::exec::{ExecLimits, run_bounded};
use wireproof_core::receipts::{DiagnosticSeverity, LeanDiagnostic, ProofCertificate};
use wireproof_core::sha256_hex;
use wireproof_core::time::utc_now_rfc3339;

use crate::statement_lock::{
    LockViolation, LockedSource, StatementLockManifest, verify_statement_lock,
};

/// Axioms a certified theorem may depend on.
pub const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Environment variables forwarded to Lean (everything else is cleared).
const LEAN_ENV_ALLOWLIST: &[&str] = &[
    "PATH",
    "HOME",
    "ELAN_HOME",
    "ELAN_TOOLCHAIN",
    "LEAN_PATH",
    "LEAN_SYSROOT",
    "LEAN_SRC_PATH",
    "LAKE_HOME",
    "TMPDIR",
    "LANG",
    "LC_ALL",
];

/// Verification failures that are not proof verdicts.
#[derive(Debug, thiserror::Error)]
pub enum LeanError {
    /// The candidate breaks the statement lock (Lean was not invoked).
    #[error(transparent)]
    StatementLock(#[from] LockViolation),
    /// `lean` / `lake` could not be started.
    #[error("Lean toolchain unavailable: {0}")]
    ToolUnavailable(String),
    /// Lean did not finish in time.
    #[error("Lean timed out after {0:?}")]
    Timeout(Duration),
    /// Lean produced more output than allowed.
    #[error("Lean output exceeded {limit} bytes{detail}")]
    OutputLimit {
        /// Configured byte cap.
        limit: usize,
        /// Optional summary of the first captured error diagnostic(s).
        detail: String,
    },
    /// Scratch-file I/O failed.
    #[error("I/O error: {0}")]
    Io(String),
}

impl LeanError {
    /// Transient failures may be retried by a supervisor; lock violations never.
    pub fn is_transient(&self) -> bool {
        !matches!(self, Self::StatementLock(_))
    }
}

/// Anything that can check a statement-locked Lean source.
pub trait LeanVerifier {
    /// Verifies `source` against `manifest`.
    fn verify(
        &self,
        source: &str,
        manifest: &StatementLockManifest,
    ) -> Result<ProofCertificate, LeanError>;
}

/// Outcome fields of a certificate.
struct Verdict {
    passed: bool,
    diagnostics: Vec<LeanDiagnostic>,
    axioms: BTreeMap<String, Vec<String>>,
}

fn certificate(
    source: &str,
    manifest: &StatementLockManifest,
    lean_version: String,
    verifier: String,
    verdict: Verdict,
    elapsed: Duration,
) -> ProofCertificate {
    let Verdict {
        passed,
        diagnostics,
        axioms,
    } = verdict;
    ProofCertificate {
        composition_id: manifest.composition_id.clone(),
        composition_digest: manifest.composition_digest.clone(),
        statement_lock_digest: manifest.digest(),
        source_digest: sha256_hex(source.as_bytes()),
        theorems: manifest.theorem_names(),
        lean_version,
        verifier,
        passed,
        diagnostics,
        axioms,
        elapsed_ms: u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX),
        verified_at_utc: utc_now_rfc3339(),
    }
}

/// Parses `file:line:col: severity[(code)]: message` diagnostics; continuation
/// lines are appended to the preceding message.
pub fn parse_diagnostics(output: &str) -> Vec<LeanDiagnostic> {
    let mut out: Vec<LeanDiagnostic> = Vec::new();
    for line in logical_lines(output) {
        if let Some(d) = parse_header(&line) {
            out.push(d);
        } else if axiom_line(&line).is_some() {
            continue;
        } else if let Some(last) = out.last_mut() {
            last.message.push('\n');
            last.message.push_str(&line);
        }
    }
    for d in &mut out {
        d.message = d.message.trim_end().to_string();
    }
    out
}

fn take_digits(s: &str) -> Option<(u32, &str)> {
    let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    if end == 0 {
        return None;
    }
    Some((s[..end].parse().ok()?, &s[end..]))
}

fn parse_header(line: &str) -> Option<LeanDiagnostic> {
    for (idx, _) in line.match_indices(':') {
        let Some((l, rest)) = take_digits(&line[idx + 1..]) else {
            continue;
        };
        let Some(rest) = rest.strip_prefix(':') else {
            continue;
        };
        let Some((c, rest)) = take_digits(rest) else {
            continue;
        };
        let Some(rest) = rest.strip_prefix(": ") else {
            continue;
        };
        let (severity, rest) = if let Some(r) = rest.strip_prefix("error") {
            (DiagnosticSeverity::Error, r)
        } else if let Some(r) = rest.strip_prefix("warning") {
            (DiagnosticSeverity::Warning, r)
        } else if let Some(r) = rest.strip_prefix("info") {
            (DiagnosticSeverity::Info, r)
        } else {
            continue;
        };
        let rest = match rest.strip_prefix('(') {
            Some(r) => r.split_once(')').map_or(r, |(_, after)| after),
            None => rest,
        };
        let Some(message) = rest.strip_prefix(": ").or_else(|| rest.strip_prefix(':')) else {
            continue;
        };
        return Some(LeanDiagnostic {
            severity,
            file: line[..idx].to_string(),
            line: l,
            column: c,
            message: message.to_string(),
        });
    }
    None
}

/// Parses `'X' depends on axioms: [a, b]` / `'X' does not depend on any axioms`
/// (optionally behind a diagnostic header).
fn axiom_line(line: &str) -> Option<(String, Vec<String>)> {
    let text = parse_header(line).map_or_else(|| line.to_string(), |d| d.message);
    let text = text.trim();
    let rest = text.strip_prefix('\'')?;
    let (name, rest) = rest.split_once('\'')?;
    if rest.trim() == "does not depend on any axioms" {
        return Some((name.to_string(), Vec::new()));
    }
    let list = rest.trim().strip_prefix("depends on axioms:")?.trim();
    let list = list.strip_prefix('[')?.strip_suffix(']')?;
    Some((
        name.to_string(),
        list.split(',')
            .map(|a| a.trim().to_string())
            .filter(|a| !a.is_empty())
            .collect(),
    ))
}

/// Collects every axiom report in `output`.
pub fn parse_axiom_reports(output: &str) -> BTreeMap<String, Vec<String>> {
    logical_lines(output)
        .iter()
        .filter_map(|l| axiom_line(l))
        .collect()
}

/// Longest wrapped axiom list we will join (one axiom per line).
const MAX_AXIOM_WRAP: usize = 4096;

fn opens_axiom_list(line: &str) -> bool {
    let text = parse_header(line).map_or_else(|| line.to_string(), |d| d.message);
    let t = text.trim();
    t.starts_with('\'') && t.contains("' depends on axioms: [") && !t.contains(']')
}

/// Output lines with `#print axioms` reports that Lean wrapped at its
/// pretty-printer width joined back into single lines.
fn logical_lines(output: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut lines = output.lines();
    while let Some(line) = lines.next() {
        let mut joined = line.to_string();
        if opens_axiom_list(line) {
            for next in lines.by_ref().take(MAX_AXIOM_WRAP) {
                joined.push(' ');
                joined.push_str(next.trim());
                if next.contains(']') {
                    break;
                }
            }
        }
        out.push(joined);
    }
    out
}

/// Runs a real Lean toolchain.
#[derive(Debug)]
pub struct SubprocessLeanVerifier {
    /// Command prefix, e.g. `["lean"]` or `["lake", "env", "lean"]`.
    pub command: Vec<String>,
    /// Working directory (the Lake project root for `lake env`).
    pub working_dir: Option<PathBuf>,
    /// Hard timeout per compilation.
    pub timeout: Duration,
    /// Output cap.
    pub max_output_bytes: usize,
    version: OnceLock<String>,
}

impl SubprocessLeanVerifier {
    /// `lean` from `PATH`.
    pub fn lean() -> Self {
        Self::with_command(vec!["lean".into()], None)
    }

    /// `lake env lean` inside a Lake project.
    pub fn lake(project_dir: impl Into<PathBuf>) -> Self {
        Self::with_command(
            vec!["lake".into(), "env".into(), "lean".into()],
            Some(project_dir.into()),
        )
    }

    /// Custom command prefix.
    pub fn with_command(command: Vec<String>, working_dir: Option<PathBuf>) -> Self {
        Self {
            command,
            working_dir,
            timeout: Duration::from_secs(300),
            max_output_bytes: 4 * 1024 * 1024,
            version: OnceLock::new(),
        }
    }

    fn base_command(&self, extra: &[&str]) -> Result<Command, LeanError> {
        let (program, args) = self
            .command
            .split_first()
            .ok_or_else(|| LeanError::ToolUnavailable("empty Lean command".into()))?;
        let mut cmd = Command::new(program);
        cmd.args(args).args(extra).env_clear();
        for key in LEAN_ENV_ALLOWLIST {
            if let Ok(v) = std::env::var(key) {
                cmd.env(key, v);
            }
        }
        if let Some(dir) = &self.working_dir {
            cmd.current_dir(dir);
        }
        Ok(cmd)
    }

    /// `lean --version` (cached).
    pub fn probe_version(&self) -> Result<String, LeanError> {
        if let Some(v) = self.version.get() {
            return Ok(v.clone());
        }
        let mut cmd = self.base_command(&["--version"])?;
        let out = run_bounded(
            &mut cmd,
            &ExecLimits {
                timeout: Duration::from_secs(60),
                max_output_bytes: 64 * 1024,
            },
        )
        .map_err(|e| LeanError::ToolUnavailable(format!("{}: {e}", self.command.join(" "))))?;
        if out.exit_code != Some(0) {
            return Err(LeanError::ToolUnavailable(format!(
                "`{} --version` failed: {}",
                self.command.join(" "),
                out.stderr_text().trim()
            )));
        }
        let v = out.stdout_text().trim().to_string();
        Ok(self.version.get_or_init(|| v).clone())
    }
}

impl LeanVerifier for SubprocessLeanVerifier {
    fn verify(
        &self,
        source: &str,
        manifest: &StatementLockManifest,
    ) -> Result<ProofCertificate, LeanError> {
        let locked = verify_statement_lock(manifest, source)?;
        let version = self.probe_version()?;
        let scratch = tempfile::tempdir().map_err(|e| LeanError::Io(e.to_string()))?;
        let file = scratch.path().join("WireproofCandidate.lean");
        let mut audited = source.to_string();
        audited.push_str("\n\n-- wireproof: axiom audit (appended by the verifier)\n");
        for name in manifest.theorems.keys() {
            audited.push_str(&format!("#print axioms {name}\n"));
        }
        std::fs::write(&file, &audited).map_err(|e| LeanError::Io(e.to_string()))?;

        let mut cmd = self.base_command(&[&file.to_string_lossy()])?;
        let start = Instant::now();
        let out = run_bounded(
            &mut cmd,
            &ExecLimits {
                timeout: self.timeout,
                max_output_bytes: self.max_output_bytes,
            },
        )
        .map_err(|e| LeanError::ToolUnavailable(format!("{}: {e}", self.command.join(" "))))?;
        if out.timed_out {
            return Err(LeanError::Timeout(self.timeout));
        }
        if out.stdout_truncated || out.stderr_truncated {
            let text = format!("{}\n{}", out.stdout_text(), out.stderr_text());
            let detail = summarize_truncated_errors(&text);
            return Err(LeanError::OutputLimit {
                limit: self.max_output_bytes,
                detail,
            });
        }
        let text = format!("{}\n{}", out.stdout_text(), out.stderr_text());
        let mut diagnostics = parse_diagnostics(&text);
        let axioms = parse_axiom_reports(&text);
        audit(&locked, manifest, &axioms, &mut diagnostics);
        let passed = out.exit_code == Some(0)
            && !diagnostics
                .iter()
                .any(|d| d.severity == DiagnosticSeverity::Error);
        Ok(certificate(
            source,
            manifest,
            version,
            format!("subprocess:{}", self.command.join(" ")),
            Verdict {
                passed,
                diagnostics,
                axioms,
            },
            start.elapsed(),
        ))
    }
}

/// Summarizes up to the first 5 error diagnostics captured before the output
/// cap truncated Lean's stdout/stderr, so verbose tactic failures stay actionable.
fn summarize_truncated_errors(text: &str) -> String {
    let errors: Vec<String> = parse_diagnostics(text)
        .into_iter()
        .filter(|d| d.severity == DiagnosticSeverity::Error)
        .take(5)
        .map(|d| {
            let first: String = d
                .message
                .lines()
                .next()
                .unwrap_or_default()
                .chars()
                .take(120)
                .collect();
            format!("{}:{}: {first}", d.line, d.column)
        })
        .collect();
    if errors.is_empty() {
        String::new()
    } else {
        format!(" (first error(s): {})", errors.join("; "))
    }
}

/// Adds error diagnostics for theorems with missing or non-standard axiom reports.
fn audit(
    locked: &LockedSource,
    manifest: &StatementLockManifest,
    axioms: &BTreeMap<String, Vec<String>>,
    diagnostics: &mut Vec<LeanDiagnostic>,
) {
    for name in manifest.theorems.keys() {
        let line = locked.theorem(name).map_or(1, |t| t.first_line);
        let message = match axioms.get(name) {
            None => format!("axiom audit: no `#print axioms` report for `{name}`"),
            Some(list) => {
                let bad: Vec<&String> = list
                    .iter()
                    .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
                    .collect();
                if bad.is_empty() {
                    continue;
                }
                format!(
                    "axiom audit: `{name}` depends on non-standard axioms {}",
                    bad.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        };
        diagnostics.push(LeanDiagnostic {
            severity: DiagnosticSeverity::Error,
            file: "<wireproof-audit>".into(),
            line,
            column: 0,
            message,
        });
    }
}

/// One scripted mock verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MockOutcome {
    /// All theorems verified.
    Pass,
    /// Fail with an error diagnostic located inside the named theorem.
    FailTheorem {
        /// Fully-qualified theorem name.
        theorem: String,
        /// Error message.
        message: String,
    },
    /// Fail with arbitrary diagnostics.
    Fail(Vec<LeanDiagnostic>),
}

/// Deterministic test double. It enforces the statement lock exactly like the
/// real driver, then replays scripted verdicts (falling back to `default`).
#[derive(Debug)]
pub struct MockLeanVerifier {
    script: Mutex<VecDeque<MockOutcome>>,
    default: MockOutcome,
    calls: AtomicUsize,
    sources: Mutex<Vec<String>>,
}

impl MockLeanVerifier {
    /// Every lock-valid source passes.
    pub fn always_pass() -> Self {
        Self::scripted(Vec::new(), MockOutcome::Pass)
    }

    /// Replays `script`, then answers `default`.
    pub fn scripted(script: Vec<MockOutcome>, default: MockOutcome) -> Self {
        Self {
            script: Mutex::new(script.into()),
            default,
            calls: AtomicUsize::new(0),
            sources: Mutex::new(Vec::new()),
        }
    }

    /// Number of lock-valid sources that reached the (mock) prover.
    pub fn calls(&self) -> usize {
        self.calls.load(Ordering::SeqCst)
    }

    /// Sources that reached the prover.
    pub fn seen_sources(&self) -> Vec<String> {
        self.sources.lock().map(|s| s.clone()).unwrap_or_default()
    }
}

impl LeanVerifier for MockLeanVerifier {
    fn verify(
        &self,
        source: &str,
        manifest: &StatementLockManifest,
    ) -> Result<ProofCertificate, LeanError> {
        let locked = verify_statement_lock(manifest, source)?;
        self.calls.fetch_add(1, Ordering::SeqCst);
        if let Ok(mut s) = self.sources.lock() {
            s.push(source.to_string());
        }
        let outcome = self
            .script
            .lock()
            .ok()
            .and_then(|mut q| q.pop_front())
            .unwrap_or_else(|| self.default.clone());
        let diagnostics = match outcome {
            MockOutcome::Pass => Vec::new(),
            MockOutcome::Fail(d) => d,
            MockOutcome::FailTheorem { theorem, message } => {
                let line = locked.theorem(&theorem).map_or(1, |t| t.last_line);
                vec![LeanDiagnostic {
                    severity: DiagnosticSeverity::Error,
                    file: "mock.lean".into(),
                    line,
                    column: 2,
                    message,
                }]
            }
        };
        let passed = !diagnostics
            .iter()
            .any(|d| d.severity == DiagnosticSeverity::Error);
        let axioms = if passed {
            manifest
                .theorems
                .keys()
                .map(|k| (k.clone(), vec!["propext".to_string()]))
                .collect()
        } else {
            BTreeMap::new()
        };
        Ok(certificate(
            source,
            manifest,
            "mock".into(),
            "mock".into(),
            Verdict {
                passed,
                diagnostics,
                axioms,
            },
            Duration::ZERO,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::statement_lock::build_manifest;

    const SRC: &str = "namespace T\ntheorem t1 : True := by\n  trivial\nend T\n";

    #[test]
    fn diagnostics_parser_handles_codes_and_continuations() {
        let out = "x.lean:5:8: error(lean.unknownIdentifier): Unknown constant `Rat.foo`\n\
                   x.lean:12:2: error: unsolved goals\nk e : Rat\n⊢ False\n\
                   x.lean:15:8: warning: declaration uses `sorry`\n\
                   'T.t1' depends on axioms: [propext, sorryAx]\n\
                   'T.t2' does not depend on any axioms\n";
        let d = parse_diagnostics(out);
        assert_eq!(d.len(), 3);
        assert_eq!(d[0].message, "Unknown constant `Rat.foo`");
        assert_eq!((d[0].line, d[0].column), (5, 8));
        assert_eq!(d[1].message, "unsolved goals\nk e : Rat\n⊢ False");
        assert_eq!(d[2].severity, DiagnosticSeverity::Warning);
        let ax = parse_axiom_reports(out);
        assert_eq!(
            ax["T.t1"],
            vec!["propext".to_string(), "sorryAx".to_string()]
        );
        assert!(ax["T.t2"].is_empty());
        let ax = parse_axiom_reports("f.lean:9:0: info: 'T.t3' depends on axioms: [Quot.sound]");
        assert_eq!(ax["T.t3"], vec!["Quot.sound".to_string()]);
        // Lean wraps long reports at its pretty-printer width.
        let wrapped = "'A.very_long_theorem_name' depends on axioms: [propext,\n Classical.choice,\n sorryAx]\n\
                       x.lean:3:0: error: boom\n";
        let ax = parse_axiom_reports(wrapped);
        assert_eq!(
            ax["A.very_long_theorem_name"],
            vec![
                "propext".to_string(),
                "Classical.choice".into(),
                "sorryAx".into()
            ]
        );
        let d = parse_diagnostics(wrapped);
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].message, "boom");
    }

    #[test]
    fn axiom_audit_flags_missing_and_nonstandard_axioms() {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let locked = verify_statement_lock(&m, SRC).unwrap();
        let mut diags = Vec::new();
        audit(&locked, &m, &BTreeMap::new(), &mut diags);
        assert!(diags[0].message.contains("no `#print axioms` report"));
        let mut diags = Vec::new();
        let ax = [("T.t1".to_string(), vec!["propext".into(), "sorryAx".into()])].into();
        audit(&locked, &m, &ax, &mut diags);
        assert!(diags[0].message.contains("sorryAx"));
        assert_eq!(diags[0].line, 2);
        let mut diags = Vec::new();
        let ax = [("T.t1".to_string(), vec!["Classical.choice".into()])].into();
        audit(&locked, &m, &ax, &mut diags);
        assert!(diags.is_empty());
    }

    #[test]
    fn mock_enforces_lock_before_counting_a_call() {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let v = MockLeanVerifier::always_pass();
        let cert = v.verify(SRC, &m).unwrap();
        assert!(cert.passed);
        assert_eq!(cert.statement_lock_digest, m.digest());
        assert_eq!(cert.theorems, vec!["T.t1".to_string()]);
        let tampered = SRC.replace("True", "1 = 1");
        assert!(matches!(
            v.verify(&tampered, &m),
            Err(LeanError::StatementLock(_))
        ));
        assert!(matches!(
            v.verify(&SRC.replace("trivial", "sorry"), &m),
            Err(LeanError::StatementLock(_))
        ));
        assert_eq!(v.calls(), 1, "tampered sources must never reach the prover");
    }

    #[test]
    fn mock_scripted_failures() {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let v = MockLeanVerifier::scripted(
            vec![MockOutcome::FailTheorem {
                theorem: "T.t1".into(),
                message: "unsolved goals".into(),
            }],
            MockOutcome::Pass,
        );
        let c1 = v.verify(SRC, &m).unwrap();
        assert!(!c1.passed);
        assert_eq!(c1.diagnostics[0].line, 3);
        assert!(v.verify(SRC, &m).unwrap().passed);
    }

    #[test]
    fn truncated_output_summary_extracts_first_errors() {
        let noisy = "WireproofCandidate.lean:12:4: warning: unused variable\n\
                     WireproofCandidate.lean:45:2: error: `grind` failed\n[grind] huge dump\n\
                     WireproofCandidate.lean:99:2: error: unsolved goals\n";
        let detail = summarize_truncated_errors(noisy);
        assert!(detail.contains("45:2: `grind` failed"), "{detail}");
        assert!(detail.contains("99:2: unsolved goals"), "{detail}");
        assert!(!detail.contains("unused variable"), "{detail}");
        assert_eq!(summarize_truncated_errors("no diagnostics here"), "");
    }

    #[test]
    fn missing_toolchain_is_reported_not_panicked() {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let v = SubprocessLeanVerifier::with_command(
            vec!["/nonexistent/wireproof-lean-binary".into()],
            None,
        );
        let err = v.verify(SRC, &m).unwrap_err();
        assert!(matches!(err, LeanError::ToolUnavailable(_)), "{err}");
        assert!(err.is_transient());
        // But a tampered file is rejected before the toolchain is even probed.
        let err = v.verify(&SRC.replace("trivial", "sorry"), &m).unwrap_err();
        assert!(matches!(err, LeanError::StatementLock(_)));
        assert!(!err.is_transient());
    }

    /// Live checks against a real toolchain: `cargo test -- --ignored`.
    /// `WIREPROOF_LEAN_BIN` may point at a `lean` binary (default: `lean` on PATH).
    mod live {
        use super::*;
        use crate::emit::{emit_lean, tests::beam};
        use crate::repair::{RepairConfig, RepairOutcome, repair_proofs};
        use wireproof_llm::ScriptedMockClient;

        fn live_verifier() -> SubprocessLeanVerifier {
            let bin = std::env::var("WIREPROOF_LEAN_BIN").unwrap_or_else(|_| "lean".into());
            let mut v = SubprocessLeanVerifier::with_command(vec![bin], None);
            v.timeout = Duration::from_secs(600);
            v
        }

        #[test]
        #[ignore = "requires a Lean 4 toolchain"]
        fn live_lean_certifies_the_emitted_beam_module() {
            let out = emit_lean(&beam()).unwrap();
            let cert = live_verifier().verify(&out.source, &out.manifest).unwrap();
            assert!(cert.passed, "{:#?}\n{}", cert.diagnostics, out.source);
            assert!(cert.lean_version.contains("Lean"), "{}", cert.lean_version);
            for name in out.manifest.theorems.keys() {
                assert!(cert.axioms.contains_key(name), "no axiom report for {name}");
            }
        }

        #[test]
        #[ignore = "requires a Lean 4 toolchain"]
        fn live_lean_reports_failures_and_repair_fixes_them() {
            let out = emit_lean(&beam()).unwrap();
            let locked = verify_statement_lock(&out.manifest, &out.source).unwrap();
            let first = &locked.theorems[0];
            let mut broken = out.source.clone();
            broken.replace_range(first.body_start..first.body_end, "\n  rfl");
            let v = live_verifier();
            let cert = v.verify(&broken, &out.manifest).unwrap();
            assert!(!cert.passed);
            let err = cert
                .diagnostics
                .iter()
                .find(|d| d.severity == DiagnosticSeverity::Error)
                .expect("an error diagnostic");
            let at = verify_statement_lock(&out.manifest, &broken).unwrap();
            assert_eq!(
                at.theorem_at_line(err.line).map(|t| t.name.as_str()),
                Some(first.name.as_str()),
                "{:#?}",
                cert.diagnostics
            );
            let llm = ScriptedMockClient::new([
                "`grind` alone cannot see through the definition:\n```lean\nintro E I hE hI\nexact Rat.mul_pos hE hI\n```",
            ]);
            let res = repair_proofs(
                &v,
                &llm,
                &broken,
                &out.manifest,
                cert,
                &RepairConfig::default(),
            )
            .unwrap();
            assert_eq!(
                res.trace.outcome,
                RepairOutcome::Repaired,
                "{:#?}",
                res.trace
            );
            assert!(res.certificate.passed);
        }

        #[test]
        #[ignore = "requires a Lean 4 toolchain"]
        fn live_axiom_report_format_is_parsed() {
            // The audit logic is covered offline; this pins the real output format.
            let src = "namespace T\ntheorem t1 : True := by\n  trivial\nend T\n";
            let m = build_manifest(src, "c", "d").unwrap();
            let cert = live_verifier().verify(src, &m).unwrap();
            assert!(cert.passed, "{:#?}", cert.diagnostics);
            assert_eq!(cert.axioms.get("T.t1"), Some(&Vec::new()));
        }
    }
}
