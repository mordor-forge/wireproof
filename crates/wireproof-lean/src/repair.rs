//! Bounded, statement-locked proof repair.
//!
//! Given a failed [`ProofCertificate`], each attempt sends the LLM *only* the
//! failing theorem and its diagnostics, takes back a tactic block, and splices
//! it strictly inside that theorem's `:= by` body (re-indented so no line can
//! reach column 0). The candidate is checked against the statement lock
//! **before** the verifier sees it; by default a tampering response aborts
//! the loop. Every attempt, including rejected ones, is recorded in a
//! [`RepairTrace`].

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};
use wireproof_core::receipts::{DiagnosticSeverity, LeanDiagnostic, ProofCertificate};
use wireproof_core::sha256_hex;
use wireproof_llm::{CompletionRequest, LlmClient};

use crate::emit::indent_proof;
use crate::statement_lock::{
    LockViolation, LockedSource, LockedTheorem, StatementLockManifest, verify_statement_lock,
};
use crate::verifier::{LeanError, LeanVerifier};

/// Repair-loop limits.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RepairConfig {
    /// Maximum repair rounds (one LLM call per failing theorem, one
    /// verification per round).
    #[serde(default = "default_attempts")]
    pub max_attempts: u32,
    /// Stop immediately when a response breaks the statement lock.
    #[serde(default = "default_true")]
    pub abort_on_tamper: bool,
    /// Completion token cap per request.
    #[serde(default)]
    pub max_tokens: Option<u32>,
    /// Sampling temperature per request.
    #[serde(default)]
    pub temperature: Option<f32>,
}

fn default_attempts() -> u32 {
    3
}

fn default_true() -> bool {
    true
}

impl Default for RepairConfig {
    fn default() -> Self {
        Self {
            max_attempts: default_attempts(),
            abort_on_tamper: true,
            max_tokens: Some(2048),
            temperature: Some(0.0),
        }
    }
}

/// One theorem's patch inside an attempt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremPatch {
    /// Fully-qualified theorem name.
    pub theorem: String,
    /// SHA-256 of the prompt sent.
    pub prompt_sha256: String,
    /// Raw model response (absent if the request failed).
    pub response: Option<String>,
    /// Tactic block extracted from the response.
    pub proof_body: Option<String>,
}

/// What happened to one attempt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AttemptOutcome {
    /// The LLM request failed.
    LlmError {
        /// Error text (secrets are already redacted by the client).
        message: String,
    },
    /// The response contained no tactic block.
    EmptyResponse,
    /// The spliced candidate broke the statement lock; Lean was not run.
    Rejected {
        /// The lock violations.
        violations: LockViolation,
    },
    /// Lean ran and the proofs still fail.
    StillFailing {
        /// Number of error diagnostics.
        errors: usize,
    },
    /// Lean accepted every theorem.
    Verified,
    /// The verifier could not run (tool missing, timeout, …).
    VerifierError {
        /// Error text.
        message: String,
    },
}

/// One repair round.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepairAttempt {
    /// 1-based round number.
    pub attempt: u32,
    /// Per-theorem prompts and responses.
    pub patches: Vec<TheoremPatch>,
    /// Digest of the spliced candidate, when one was produced.
    pub candidate_digest: Option<String>,
    /// Result.
    pub outcome: AttemptOutcome,
}

/// Final state of the loop.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RepairOutcome {
    /// The initial certificate already passed; nothing was attempted.
    AlreadyPassing,
    /// A candidate passed verification.
    Repaired,
    /// `max_attempts` rounds were used without success.
    Exhausted,
    /// A response tried to break the statement lock.
    AbortedOnTamper,
    /// Errors exist that no theorem body can fix (e.g. in definitions).
    Unrepairable {
        /// Explanation.
        reason: String,
    },
    /// The verifier failed to run.
    VerifierError {
        /// Error text.
        message: String,
    },
}

/// Audit log of a repair run.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RepairTrace {
    /// Composition the proofs belong to.
    pub composition_id: String,
    /// Lock every candidate was held to.
    pub statement_lock_digest: String,
    /// Digest of the source the loop started from.
    pub initial_source_digest: String,
    /// Configuration used.
    pub config: RepairConfig,
    /// Every attempt in order.
    pub attempts: Vec<RepairAttempt>,
    /// Final state.
    pub outcome: RepairOutcome,
}

/// Result of [`repair_proofs`]: the last verified source with its certificate.
#[derive(Debug, Clone)]
pub struct RepairResult {
    /// Last source that passed the lock and was verified.
    pub source: String,
    /// Certificate of `source`.
    pub certificate: ProofCertificate,
    /// Audit log.
    pub trace: RepairTrace,
}

impl RepairResult {
    /// Whether the final certificate passed.
    pub fn passed(&self) -> bool {
        self.certificate.passed
    }
}

const SYSTEM_PROMPT: &str = "You repair Lean 4 tactic proofs (core Lean 4, no Mathlib). \
Reply with ONLY the replacement tactic block that follows `:= by`. \
Do not restate or change the theorem statement and do not add declarations. \
Never use sorry, admit, axioms, native_decide, decide!, or any metaprogramming. \
A single fenced ```lean block is accepted.";

/// Errors that some theorem body could fix, grouped by theorem (source order).
fn failing_theorems<'a>(
    locked: &'a LockedSource,
    diagnostics: &'a [LeanDiagnostic],
) -> (Vec<(&'a LockedTheorem, Vec<&'a LeanDiagnostic>)>, usize) {
    let mut by_name: BTreeMap<&str, Vec<&LeanDiagnostic>> = BTreeMap::new();
    let mut unattributed = 0;
    for d in diagnostics
        .iter()
        .filter(|d| d.severity == DiagnosticSeverity::Error)
    {
        match locked.theorem_at_line(d.line) {
            Some(t) => by_name.entry(t.name.as_str()).or_default().push(d),
            None => unattributed += 1,
        }
    }
    let ordered = locked
        .theorems
        .iter()
        .filter_map(|t| by_name.remove(t.name.as_str()).map(|ds| (t, ds)))
        .collect();
    (ordered, unattributed)
}

/// Builds the constrained prompt: the failing theorem's own lines plus its
/// diagnostics (line numbers relative to the theorem), nothing else.
pub fn build_repair_prompt(
    source: &str,
    theorem: &LockedTheorem,
    diagnostics: &[&LeanDiagnostic],
) -> CompletionRequest {
    let first = theorem.first_line as usize;
    let snippet: Vec<&str> = source
        .lines()
        .skip(first.saturating_sub(1))
        .take((theorem.last_line as usize + 1).saturating_sub(first))
        .collect();
    let mut user = String::new();
    let _ = writeln!(
        user,
        "Theorem `{}` (its statement is locked and must not change):\n```lean\n{}\n```\n",
        theorem.name,
        snippet.join("\n")
    );
    let _ = writeln!(user, "Lean diagnostics (lines relative to the theorem):");
    for d in diagnostics {
        let rel = (d.line + 1).saturating_sub(theorem.first_line);
        let _ = writeln!(user, "- line {rel}, col {}: {}", d.column, d.message);
    }
    let _ = write!(
        user,
        "\nReturn the new tactic proof body for `{}` only.",
        theorem.name
    );
    CompletionRequest::new(SYSTEM_PROMPT, user)
}

/// Extracts a tactic block from a model reply: first fenced block if any,
/// otherwise the whole text; drops a restated `… := by` prefix or a leading
/// `by`.
pub fn extract_proof_body(response: &str) -> String {
    let mut text = response.trim();
    if let Some(open) = text.find("```") {
        let after = &text[open + 3..];
        let after = after.split_once('\n').map_or("", |(_, rest)| rest);
        text = after.find("```").map_or(after, |close| &after[..close]);
    }
    let mut text = text.trim_matches('\n').to_string();
    let head = text.trim_start();
    if head.starts_with("theorem ") || head.starts_with("lemma ") {
        if let Some(i) = text.find(":= by") {
            text = text[i + ":= by".len()..].to_string();
        }
    }
    let head = text.trim_start();
    if head == "by" {
        return String::new();
    }
    if let Some(rest) = head.strip_prefix("by") {
        if rest.starts_with(char::is_whitespace) {
            text = rest.trim_start_matches([' ', '\t']).to_string();
        }
    }
    text.trim_matches('\n').trim_end().to_string()
}

/// Replaces the bodies of `patches` (theorem → new tactic block) in `source`.
/// Bodies are re-indented by two spaces so no line can reach column 0.
pub fn splice_proofs(
    source: &str,
    locked: &LockedSource,
    patches: &BTreeMap<String, String>,
) -> String {
    let mut targets: Vec<&LockedTheorem> = locked
        .theorems
        .iter()
        .filter(|t| patches.contains_key(&t.name))
        .collect();
    targets.sort_by_key(|t| std::cmp::Reverse(t.body_start));
    let mut out = source.to_string();
    for t in targets {
        let body = indent_proof(&patches[&t.name]);
        out.replace_range(t.body_start..t.body_end, &format!("\n{body}"));
    }
    out
}

/// Runs the bounded repair loop starting from `source` and its failed
/// `initial` certificate.
pub fn repair_proofs(
    verifier: &dyn LeanVerifier,
    llm: &dyn LlmClient,
    source: &str,
    manifest: &StatementLockManifest,
    initial: ProofCertificate,
    config: &RepairConfig,
) -> Result<RepairResult, LeanError> {
    // The starting point must itself honour the lock.
    verify_statement_lock(manifest, source)?;
    let mut trace = RepairTrace {
        composition_id: manifest.composition_id.clone(),
        statement_lock_digest: manifest.digest(),
        initial_source_digest: sha256_hex(source.as_bytes()),
        config: config.clone(),
        attempts: Vec::new(),
        outcome: RepairOutcome::Exhausted,
    };
    let mut current = source.to_string();
    let mut cert = initial;
    if cert.passed {
        trace.outcome = RepairOutcome::AlreadyPassing;
        return Ok(RepairResult {
            source: current,
            certificate: cert,
            trace,
        });
    }

    for attempt in 1..=config.max_attempts {
        let locked = verify_statement_lock(manifest, &current)?;
        let (failing, unattributed) = failing_theorems(&locked, &cert.diagnostics);
        if failing.is_empty() {
            trace.outcome = RepairOutcome::Unrepairable {
                reason: format!(
                    "{unattributed} error(s) lie outside every theorem body; only proofs may be repaired"
                ),
            };
            break;
        }

        let mut patches = Vec::new();
        let mut bodies = BTreeMap::new();
        let mut llm_error = None;
        for (theorem, diags) in &failing {
            let mut req = build_repair_prompt(&current, theorem, diags);
            req.max_tokens = config.max_tokens;
            req.temperature = config.temperature;
            let prompt_sha256 =
                sha256_hex(serde_json::to_string(&req).unwrap_or_default().as_bytes());
            match llm.complete(&req) {
                Ok(resp) => {
                    let body = extract_proof_body(&resp.content);
                    patches.push(TheoremPatch {
                        theorem: theorem.name.clone(),
                        prompt_sha256,
                        response: Some(resp.content),
                        proof_body: (!body.trim().is_empty()).then(|| body.clone()),
                    });
                    if !body.trim().is_empty() {
                        bodies.insert(theorem.name.clone(), body);
                    }
                }
                Err(e) => {
                    patches.push(TheoremPatch {
                        theorem: theorem.name.clone(),
                        prompt_sha256,
                        response: None,
                        proof_body: None,
                    });
                    llm_error = Some(e.to_string());
                    break;
                }
            }
        }

        let mut record = RepairAttempt {
            attempt,
            patches,
            candidate_digest: None,
            outcome: AttemptOutcome::EmptyResponse,
        };
        if let Some(message) = llm_error {
            record.outcome = AttemptOutcome::LlmError { message };
            trace.attempts.push(record);
            continue;
        }
        if bodies.is_empty() {
            trace.attempts.push(record);
            continue;
        }

        let candidate = splice_proofs(&current, &locked, &bodies);
        record.candidate_digest = Some(sha256_hex(candidate.as_bytes()));
        // Hard boundary: lock check before the verifier ever sees the file.
        if let Err(violations) = verify_statement_lock(manifest, &candidate) {
            record.outcome = AttemptOutcome::Rejected { violations };
            trace.attempts.push(record);
            if config.abort_on_tamper {
                trace.outcome = RepairOutcome::AbortedOnTamper;
                break;
            }
            continue;
        }
        match verifier.verify(&candidate, manifest) {
            Ok(new_cert) => {
                let passed = new_cert.passed;
                record.outcome = if passed {
                    AttemptOutcome::Verified
                } else {
                    AttemptOutcome::StillFailing {
                        errors: new_cert
                            .diagnostics
                            .iter()
                            .filter(|d| d.severity == DiagnosticSeverity::Error)
                            .count(),
                    }
                };
                trace.attempts.push(record);
                current = candidate;
                cert = new_cert;
                if passed {
                    trace.outcome = RepairOutcome::Repaired;
                    break;
                }
            }
            Err(e) => {
                record.outcome = AttemptOutcome::VerifierError {
                    message: e.to_string(),
                };
                trace.attempts.push(record);
                trace.outcome = RepairOutcome::VerifierError {
                    message: e.to_string(),
                };
                break;
            }
        }
    }

    Ok(RepairResult {
        source: current,
        certificate: cert,
        trace,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::statement_lock::{Violation, build_manifest};
    use crate::verifier::{MockLeanVerifier, MockOutcome};
    use wireproof_llm::{LlmError, MockReply, ScriptedMockClient};

    const SRC: &str = "namespace T\n\n/-- doc -/\ntheorem pos (x : Nat) (h : 0 < x) :\n    0 < x + 1 := by\n  omega_wrong\n\ntheorem two : 1 + 1 = 2 := by\n  rfl\n\nend T\n";

    fn setup() -> (StatementLockManifest, ProofCertificate) {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let failing = MockLeanVerifier::scripted(
            vec![MockOutcome::FailTheorem {
                theorem: "T.pos".into(),
                message: "unknown tactic".into(),
            }],
            MockOutcome::Pass,
        );
        let cert = failing.verify(SRC, &m).unwrap();
        assert!(!cert.passed);
        (m, cert)
    }

    #[test]
    fn prompt_contains_only_the_failing_theorem() {
        let (m, cert) = setup();
        let locked = verify_statement_lock(&m, SRC).unwrap();
        let (failing, _) = failing_theorems(&locked, &cert.diagnostics);
        assert_eq!(failing.len(), 1);
        let req = build_repair_prompt(SRC, failing[0].0, &failing[0].1);
        let user = &req.messages[1].content;
        assert!(user.contains("theorem pos (x : Nat)"));
        assert!(user.contains("omega_wrong"));
        assert!(user.contains("line 3, col 2: unknown tactic"));
        assert!(
            !user.contains("theorem two"),
            "other theorems leaked: {user}"
        );
        assert!(!user.contains("doc"), "docstrings/context leaked: {user}");
    }

    #[test]
    fn proof_body_extraction() {
        assert_eq!(extract_proof_body("```lean\nby\n  omega\n```"), "  omega");
        assert_eq!(extract_proof_body("by omega"), "omega");
        assert_eq!(extract_proof_body("simp\nomega"), "simp\nomega");
        assert_eq!(
            extract_proof_body("theorem pos (x : Nat) : 0 < x + 1 := by\n  omega"),
            "  omega"
        );
        assert_eq!(extract_proof_body("bypass_tac"), "bypass_tac");
        assert_eq!(extract_proof_body("```\n```"), "");
    }

    #[test]
    fn diagnostic_then_fix_succeeds() {
        let (m, cert) = setup();
        let verifier = MockLeanVerifier::scripted(
            vec![MockOutcome::FailTheorem {
                theorem: "T.pos".into(),
                message: "linarith failed".into(),
            }],
            MockOutcome::Pass,
        );
        let llm = ScriptedMockClient::new(["```lean\nlinarith\n```", "omega"]);
        let res = repair_proofs(&verifier, &llm, SRC, &m, cert, &RepairConfig::default()).unwrap();
        assert!(res.passed());
        assert_eq!(res.trace.outcome, RepairOutcome::Repaired);
        assert_eq!(res.trace.attempts.len(), 2);
        assert!(matches!(
            res.trace.attempts[0].outcome,
            AttemptOutcome::StillFailing { errors: 1 }
        ));
        assert_eq!(res.trace.attempts[1].outcome, AttemptOutcome::Verified);
        // The second prompt carried the new diagnostic and the new body.
        let second = &llm.requests()[1].messages[1].content;
        assert!(second.contains("linarith failed") && second.contains("linarith"));
        // Only the proof body changed; the statement is byte-identical.
        assert!(
            res.source
                .contains("    0 < x + 1 := by\n  omega\n\ntheorem two")
        );
        assert_eq!(
            res.source.replace("  omega\n", "  omega_wrong\n"),
            SRC,
            "repair touched something other than the proof body"
        );
        assert_eq!(res.certificate.statement_lock_digest, m.digest());
        assert_eq!(verifier.calls(), 2);
    }

    #[test]
    fn tampered_responses_abort_without_reaching_the_verifier() {
        let tampering = [
            "sorry",
            "exact (by admit)",
            "omega\naxiom cheat : False",
            "native_decide",
            "omega\n/- swallow the rest of the file",
            "omega\ntheorem extra : True := by\n  trivial",
        ];
        for reply in tampering {
            let (m, cert) = setup();
            let verifier = MockLeanVerifier::always_pass();
            let llm = ScriptedMockClient::new([reply, "omega"]);
            let res =
                repair_proofs(&verifier, &llm, SRC, &m, cert, &RepairConfig::default()).unwrap();
            assert_eq!(
                res.trace.outcome,
                RepairOutcome::AbortedOnTamper,
                "reply {reply:?} was not treated as tampering"
            );
            assert_eq!(
                verifier.calls(),
                0,
                "tampered candidate reached the verifier"
            );
            assert_eq!(res.source, SRC, "tampered source must not be kept");
            assert!(!res.passed());
            assert_eq!(llm.remaining(), 1, "loop continued after tampering");
            assert!(matches!(
                res.trace.attempts[0].outcome,
                AttemptOutcome::Rejected { .. }
            ));
        }
    }

    #[test]
    fn tamper_without_abort_is_recorded_and_skipped() {
        let (m, cert) = setup();
        let verifier = MockLeanVerifier::always_pass();
        let llm = ScriptedMockClient::new(["sorry", "omega"]);
        let config = RepairConfig {
            abort_on_tamper: false,
            ..RepairConfig::default()
        };
        let res = repair_proofs(&verifier, &llm, SRC, &m, cert, &config).unwrap();
        assert_eq!(res.trace.outcome, RepairOutcome::Repaired);
        let AttemptOutcome::Rejected { violations } = &res.trace.attempts[0].outcome else {
            panic!("first attempt should be rejected");
        };
        assert!(
            violations
                .any(|v| matches!(v, Violation::BannedToken { token, .. } if token == "sorry"))
        );
        assert_eq!(verifier.calls(), 1);
        // The trace is serializable for the audit log.
        let json = serde_json::to_string(&res.trace).unwrap();
        assert!(json.contains("\"kind\":\"rejected\""));
    }

    #[test]
    fn bounded_attempts_and_llm_errors() {
        let (m, cert) = setup();
        let verifier = MockLeanVerifier::scripted(
            Vec::new(),
            MockOutcome::FailTheorem {
                theorem: "T.pos".into(),
                message: "still wrong".into(),
            },
        );
        let llm = ScriptedMockClient::with_replies([
            MockReply::Error(LlmError::Transport("down".into())),
            MockReply::Content("simp".into()),
            MockReply::Content(String::new()),
            MockReply::Content("never asked".into()),
        ]);
        let res = repair_proofs(&verifier, &llm, SRC, &m, cert, &RepairConfig::default()).unwrap();
        assert_eq!(res.trace.outcome, RepairOutcome::Exhausted);
        assert_eq!(res.trace.attempts.len(), 3);
        assert!(matches!(
            res.trace.attempts[0].outcome,
            AttemptOutcome::LlmError { .. }
        ));
        assert!(matches!(
            res.trace.attempts[1].outcome,
            AttemptOutcome::StillFailing { .. }
        ));
        assert_eq!(res.trace.attempts[2].outcome, AttemptOutcome::EmptyResponse);
        assert_eq!(llm.remaining(), 1);
    }

    #[test]
    fn already_passing_and_unrepairable() {
        let m = build_manifest(SRC, "c", "d").unwrap();
        let v = MockLeanVerifier::always_pass();
        let llm = ScriptedMockClient::new(Vec::<String>::new());
        let ok = v.verify(SRC, &m).unwrap();
        let res = repair_proofs(&v, &llm, SRC, &m, ok, &RepairConfig::default()).unwrap();
        assert_eq!(res.trace.outcome, RepairOutcome::AlreadyPassing);

        let outside = MockLeanVerifier::scripted(
            vec![MockOutcome::Fail(vec![LeanDiagnostic {
                severity: DiagnosticSeverity::Error,
                file: "x.lean".into(),
                line: 1,
                column: 0,
                message: "bad namespace".into(),
            }])],
            MockOutcome::Pass,
        );
        let bad = outside.verify(SRC, &m).unwrap();
        let res = repair_proofs(&v, &llm, SRC, &m, bad, &RepairConfig::default()).unwrap();
        assert!(matches!(
            res.trace.outcome,
            RepairOutcome::Unrepairable { .. }
        ));
        assert!(llm.requests().is_empty());
    }

    #[test]
    fn tampered_starting_source_is_refused() {
        let (m, cert) = setup();
        let v = MockLeanVerifier::always_pass();
        let llm = ScriptedMockClient::new(["omega"]);
        let tampered = SRC.replace("0 < x + 1", "0 ≤ x + 1");
        let err =
            repair_proofs(&v, &llm, &tampered, &m, cert, &RepairConfig::default()).unwrap_err();
        assert!(matches!(err, LeanError::StatementLock(_)));
    }
}
