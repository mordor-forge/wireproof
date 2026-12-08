//! Sandboxed execution of numeric checks.
//!
//! [`SubprocessRunner`] runs the check in a fresh temporary directory with a
//! **cleared environment**: only a fixed `PATH`, `HOME`/`TMPDIR` pointing into
//! the sandbox and `LC_ALL=C` are set, so no host variable (API keys, tokens,
//! credentials) can reach the check. Output is capped, the process group is
//! killed on timeout, and the verdict comes from the frozen Rust grader.
//!
//! This is environment and working-directory isolation, not an OS jail: the
//! check still runs with the invoking user's filesystem permissions.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use wireproof_core::exec::{ExecLimits, run_bounded};
use wireproof_core::receipts::NumericCheckReceipt;
use wireproof_core::sha256_hex;
use wireproof_core::time::utc_now_rfc3339;

use crate::grader::{grade, parse_metrics};
use crate::spec::{NumericCheckSpec, check_relative};

/// `PATH` given to every check.
pub const SAFE_PATH: &str = "/usr/local/bin:/usr/bin:/bin";

/// The complete environment of a sandboxed check, by key.
pub const SANDBOX_ENV_KEYS: &[&str] = &["HOME", "LC_ALL", "PATH", "TMPDIR"];

/// Failures that prevent producing a receipt.
#[derive(Debug, thiserror::Error)]
pub enum RunnerError {
    /// The spec is malformed.
    #[error("invalid numeric check spec:\n- {}", .0.join("\n- "))]
    InvalidSpec(Vec<String>),
    /// A staged file is missing or escapes the spec directory.
    #[error("cannot stage `{path}`: {reason}")]
    Stage {
        /// Relative path from the spec.
        path: String,
        /// Explanation.
        reason: String,
    },
    /// The check program could not be started.
    #[error("cannot start `{program}`: {reason}")]
    Spawn {
        /// Program.
        program: String,
        /// Explanation.
        reason: String,
    },
    /// Sandbox I/O failed.
    #[error("sandbox I/O error: {0}")]
    Io(String),
}

impl RunnerError {
    /// Only sandbox I/O hiccups are worth retrying.
    pub fn is_transient(&self) -> bool {
        matches!(self, Self::Io(_))
    }
}

/// A finished check: the receipt plus captured output for display.
#[derive(Debug, Clone)]
pub struct NumericRun {
    /// Content-addressable receipt.
    pub receipt: NumericCheckReceipt,
    /// Captured stdout (lossy UTF-8).
    pub stdout: String,
    /// Captured stderr (lossy UTF-8).
    pub stderr: String,
}

/// Anything that can execute a numeric check spec.
pub trait NumericRunner {
    /// Runs `spec`; `base_dir` resolves `stage_files`.
    fn run(&self, spec: &NumericCheckSpec, base_dir: &Path) -> Result<NumericRun, RunnerError>;
}

/// Real subprocess runner.
#[derive(Debug, Clone)]
pub struct SubprocessRunner {
    /// `PATH` for the check.
    pub path_env: String,
}

impl Default for SubprocessRunner {
    fn default() -> Self {
        Self {
            path_env: SAFE_PATH.to_string(),
        }
    }
}

fn stage(
    spec: &NumericCheckSpec,
    base_dir: &Path,
    sandbox: &Path,
) -> Result<BTreeMap<String, String>, RunnerError> {
    // `Path::new("x.json").parent()` is the empty path: the current directory.
    let base_dir = if base_dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        base_dir
    };
    let base = base_dir.canonicalize().map_err(|e| RunnerError::Stage {
        path: base_dir.display().to_string(),
        reason: e.to_string(),
    })?;
    let mut staged = BTreeMap::new();
    for rel in &spec.stage_files {
        let err = |reason: String| RunnerError::Stage {
            path: rel.clone(),
            reason,
        };
        check_relative(rel).map_err(&err)?;
        let src = base
            .join(rel)
            .canonicalize()
            .map_err(|e| err(e.to_string()))?;
        if !src.starts_with(&base) {
            return Err(err("resolves outside the spec directory".into()));
        }
        if !src.is_file() {
            return Err(err("not a regular file".into()));
        }
        let bytes = std::fs::read(&src).map_err(|e| err(e.to_string()))?;
        let dst = sandbox.join(rel);
        if let Some(parent) = dst.parent() {
            std::fs::create_dir_all(parent).map_err(|e| RunnerError::Io(e.to_string()))?;
        }
        std::fs::write(&dst, &bytes).map_err(|e| RunnerError::Io(e.to_string()))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(&src)
                .map(|m| m.permissions().mode() & 0o755)
                .unwrap_or(0o644);
            std::fs::set_permissions(&dst, std::fs::Permissions::from_mode(mode))
                .map_err(|e| RunnerError::Io(e.to_string()))?;
        }
        staged.insert(rel.clone(), sha256_hex(&bytes));
    }
    Ok(staged)
}

fn resolve_program(program: &str, sandbox: &Path) -> PathBuf {
    let p = Path::new(program);
    if p.is_relative() && program.contains('/') {
        sandbox.join(p)
    } else {
        p.to_path_buf()
    }
}

fn tail(text: &str, max_chars: usize) -> String {
    let chars: Vec<char> = text.trim_end().chars().collect();
    let start = chars.len().saturating_sub(max_chars);
    chars[start..].iter().collect()
}

impl NumericRunner for SubprocessRunner {
    fn run(&self, spec: &NumericCheckSpec, base_dir: &Path) -> Result<NumericRun, RunnerError> {
        let problems = spec.problems();
        if !problems.is_empty() {
            return Err(RunnerError::InvalidSpec(problems));
        }
        let sandbox = tempfile::Builder::new()
            .prefix("wireproof-check-")
            .tempdir()
            .map_err(|e| RunnerError::Io(e.to_string()))?;
        let root = sandbox.path();
        let tmp = root.join(".tmp");
        std::fs::create_dir(&tmp).map_err(|e| RunnerError::Io(e.to_string()))?;
        let staged_inputs = stage(spec, base_dir, root)?;

        let program = resolve_program(&spec.command[0], root);
        let mut cmd = Command::new(&program);
        cmd.args(&spec.command[1..])
            .current_dir(root)
            .env_clear()
            .env("PATH", &self.path_env)
            .env("HOME", root)
            .env("TMPDIR", &tmp)
            .env("LC_ALL", "C");
        let limits = ExecLimits {
            timeout: Duration::from_secs(spec.timeout_secs),
            max_output_bytes: spec.max_output_bytes,
        };
        let out = run_bounded(&mut cmd, &limits).map_err(|e| RunnerError::Spawn {
            program: spec.command[0].clone(),
            reason: e.to_string(),
        })?;

        let stdout = out.stdout_text();
        let stderr = out.stderr_text();
        let output_truncated = out.stdout_truncated || out.stderr_truncated;
        let mut metrics = Vec::new();
        let failure = if out.timed_out {
            Some(format!(
                "timed out after {} s (process group killed)",
                spec.timeout_secs
            ))
        } else if output_truncated {
            Some(format!(
                "output exceeded {} bytes (process group killed)",
                spec.max_output_bytes
            ))
        } else if out.exit_code != Some(0) {
            let how = out.exit_code.map_or_else(
                || format!("killed by signal {}", out.signal.unwrap_or(0)),
                |c| format!("exited with code {c}"),
            );
            Some(format!("{how}: {}", tail(&stderr, 400)))
        } else {
            match parse_metrics(&stdout) {
                Ok(parsed) => {
                    metrics = grade(&spec.expectations, &parsed);
                    let failed: Vec<&str> = metrics
                        .iter()
                        .filter(|m| !m.passed)
                        .map(|m| m.metric.as_str())
                        .collect();
                    (!failed.is_empty())
                        .then(|| format!("metrics out of tolerance: {}", failed.join(", ")))
                }
                Err(e) => Some(e),
            }
        };
        let receipt = NumericCheckReceipt {
            check_id: spec.id.clone(),
            spec_digest: spec.digest(),
            composition_digest: spec.composition_digest.clone(),
            command: spec.command.clone(),
            staged_inputs,
            exit_code: out.exit_code,
            timed_out: out.timed_out,
            output_truncated,
            stdout_digest: sha256_hex(&out.stdout),
            passed: failure.is_none(),
            failure,
            metrics,
            elapsed_ms: u64::try_from(out.elapsed.as_millis()).unwrap_or(u64::MAX),
            executed_at_utc: utc_now_rfc3339(),
        };
        Ok(NumericRun {
            receipt,
            stdout,
            stderr,
        })
    }
}

/// Offline test double: grades a fixed stdout with the real frozen grader.
#[derive(Debug, Clone)]
pub struct MockRunner {
    /// Stdout to "produce".
    pub stdout: String,
}

impl NumericRunner for MockRunner {
    fn run(&self, spec: &NumericCheckSpec, _base_dir: &Path) -> Result<NumericRun, RunnerError> {
        let problems = spec.problems();
        if !problems.is_empty() {
            return Err(RunnerError::InvalidSpec(problems));
        }
        let (metrics, failure) = match parse_metrics(&self.stdout) {
            Ok(parsed) => {
                let m = grade(&spec.expectations, &parsed);
                let bad = m.iter().any(|r| !r.passed);
                (m, bad.then(|| "metrics out of tolerance".to_string()))
            }
            Err(e) => (Vec::new(), Some(e)),
        };
        Ok(NumericRun {
            receipt: NumericCheckReceipt {
                check_id: spec.id.clone(),
                spec_digest: spec.digest(),
                composition_digest: spec.composition_digest.clone(),
                command: spec.command.clone(),
                staged_inputs: BTreeMap::new(),
                exit_code: Some(0),
                timed_out: false,
                output_truncated: false,
                stdout_digest: sha256_hex(self.stdout.as_bytes()),
                passed: failure.is_none(),
                failure,
                metrics,
                elapsed_ms: 0,
                executed_at_utc: utc_now_rfc3339(),
            },
            stdout: self.stdout.clone(),
            stderr: String::new(),
        })
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::spec::tests::{near, spec};
    use std::time::Instant;

    const CANARY_KEY: &str = "WIREPROOF_CANARY_SECRET";

    fn sh(script: &str) -> NumericCheckSpec {
        spec(&["sh", "-c", script], vec![near("ratio", 1.0, 0.01)])
    }

    fn run(spec: &NumericCheckSpec) -> NumericRun {
        let dir = tempfile::tempdir().unwrap();
        SubprocessRunner::default().run(spec, dir.path()).unwrap()
    }

    #[test]
    fn passing_and_failing_checks_are_graded() {
        let s = sh(r#"echo 'log line'; echo '{"metrics": {"ratio": 1.005}}'"#);
        let ok = run(&s);
        assert!(ok.receipt.passed, "{:?}", ok.receipt);
        assert_eq!(ok.receipt.metrics[0].observed, Some(1.005));
        assert_eq!(ok.receipt.spec_digest, s.digest());
        assert_eq!(ok.receipt.composition_digest, s.composition_digest);
        assert_eq!(ok.receipt.stdout_digest, sha256_hex(ok.stdout.as_bytes()));
        let bad = run(&sh(r#"echo '{"metrics": {"ratio": 1.5}}'"#));
        assert!(!bad.receipt.passed);
        assert!(bad.receipt.failure.unwrap().contains("ratio"));
    }

    #[test]
    fn nan_infinity_and_missing_metrics_are_rejected() {
        for script in [
            r#"echo '{"metrics": {"ratio": NaN}}'"#,
            r#"echo '{"metrics": {"ratio": Infinity}}'"#,
            r#"echo '{"metrics": {"ratio": "1.0"}}'"#,
            r#"echo '{"metrics": {"other": 1.0}}'"#,
            r#"echo 'no metrics at all'"#,
        ] {
            let r = run(&sh(script));
            assert!(!r.receipt.passed, "{script} passed");
        }
    }

    #[test]
    fn nonzero_exit_fails_even_with_good_metrics() {
        let r = run(&sh(
            r#"echo '{"metrics": {"ratio": 1.0}}'; echo boom >&2; exit 3"#,
        ));
        assert!(!r.receipt.passed);
        assert_eq!(r.receipt.exit_code, Some(3));
        assert!(r.receipt.metrics.is_empty());
        assert!(
            r.receipt
                .failure
                .unwrap()
                .contains("exited with code 3: boom")
        );
    }

    #[test]
    fn timeout_kills_the_process_group() {
        let mut s = sh(r#"sleep 30 & sleep 30; echo '{"metrics": {"ratio": 1.0}}'"#);
        s.timeout_secs = 1;
        let start = Instant::now();
        let r = run(&s);
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{:?}",
            start.elapsed()
        );
        assert!(r.receipt.timed_out && !r.receipt.passed);
        assert!(r.receipt.failure.unwrap().contains("timed out"));
    }

    #[test]
    fn output_flood_is_capped() {
        let mut s = sh("yes flood");
        s.max_output_bytes = 4096;
        let r = run(&s);
        assert!(r.receipt.output_truncated && !r.receipt.passed);
        assert!(r.stdout.len() <= 4096);
    }

    #[test]
    fn environment_is_exactly_the_sandbox_allowlist() {
        let r = run(&spec(&["env"], vec![near("ratio", 1.0, 0.01)]));
        let keys: Vec<&str> = r
            .stdout
            .lines()
            .filter_map(|l| l.split_once('=').map(|(k, _)| k))
            .collect();
        assert_eq!(keys.len(), SANDBOX_ENV_KEYS.len(), "{}", r.stdout);
        for k in SANDBOX_ENV_KEYS {
            assert!(keys.contains(k), "missing {k}: {}", r.stdout);
        }
        assert!(r.stdout.contains(&format!("PATH={SAFE_PATH}\n")));
        assert!(r.stdout.contains("HOME=") && r.stdout.contains("wireproof-check-"));
    }

    /// Child half of the canary test: runs only when re-executed with the
    /// canary in its *own* process environment.
    #[test]
    #[ignore = "spawned by host_secrets_never_reach_the_check"]
    fn canary_probe_child() {
        let Ok(canary) = std::env::var(CANARY_KEY) else {
            return;
        };
        assert_eq!(
            std::env::var("OPENAI_API_KEY").as_deref(),
            Ok(canary.as_str())
        );
        let r = run(&spec(
            &[
                "sh",
                "-c",
                "env; cat /proc/self/environ 2>/dev/null | tr '\\0' '\\n'; set",
            ],
            vec![near("ratio", 1.0, 0.01)],
        ));
        assert!(!r.stdout.contains(&canary), "canary leaked:\n{}", r.stdout);
        assert!(!r.stdout.contains(CANARY_KEY) && !r.stdout.contains("OPENAI_API_KEY"));
        println!("CANARY_PROBE_OK");
    }

    #[test]
    fn host_secrets_never_reach_the_check() {
        let canary = "sk-wireproof-canary-7f3a9c";
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "sandbox::tests::canary_probe_child",
                "--ignored",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CANARY_KEY, canary)
            .env("OPENAI_API_KEY", canary)
            .env("AWS_SECRET_ACCESS_KEY", canary)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("CANARY_PROBE_OK"),
            "child failed:\n{stdout}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[test]
    fn staging_copies_files_and_refuses_escapes() {
        let base = tempfile::tempdir().unwrap();
        std::fs::create_dir(base.path().join("sub")).unwrap();
        std::fs::write(
            base.path().join("sub/check.sh"),
            "#!/bin/sh\necho '{\"metrics\": {\"ratio\": 1.0}}'\n",
        )
        .unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(
                base.path().join("sub/check.sh"),
                std::fs::Permissions::from_mode(0o755),
            )
            .unwrap();
        }
        let mut s = spec(&["./sub/check.sh"], vec![near("ratio", 1.0, 0.01)]);
        s.stage_files = vec!["sub/check.sh".into()];
        let r = SubprocessRunner::default().run(&s, base.path()).unwrap();
        assert!(r.receipt.passed, "{:?}\n{}", r.receipt, r.stderr);
        assert_eq!(r.receipt.staged_inputs.len(), 1);

        let outside = tempfile::tempdir().unwrap();
        std::fs::write(outside.path().join("secret"), "x").unwrap();
        std::os::unix::fs::symlink(outside.path().join("secret"), base.path().join("link"))
            .unwrap();
        s.stage_files = vec!["link".into()];
        let err = SubprocessRunner::default()
            .run(&s, base.path())
            .unwrap_err();
        assert!(err.to_string().contains("outside"), "{err}");
        s.stage_files = vec!["../secret".into()];
        assert!(matches!(
            SubprocessRunner::default().run(&s, base.path()),
            Err(RunnerError::InvalidSpec(_))
        ));
    }

    #[test]
    fn empty_base_dir_is_the_current_directory() {
        let r = SubprocessRunner::default()
            .run(&sh(r#"echo '{"metrics": {"ratio": 1.0}}'"#), Path::new(""))
            .unwrap();
        assert!(r.receipt.passed, "{:?}", r.receipt);
    }

    #[test]
    fn missing_program_is_an_error_not_a_verdict() {
        let s = spec(
            &["/nonexistent/wireproof-check"],
            vec![near("ratio", 1.0, 0.01)],
        );
        let dir = tempfile::tempdir().unwrap();
        let err = SubprocessRunner::default().run(&s, dir.path()).unwrap_err();
        assert!(matches!(err, RunnerError::Spawn { .. }));
        assert!(!err.is_transient());
    }

    #[test]
    fn mock_runner_uses_the_frozen_grader() {
        let s = sh("unused");
        let dir = Path::new(".");
        let pass = MockRunner {
            stdout: r#"{"metrics": {"ratio": 1.0}}"#.into(),
        };
        assert!(pass.run(&s, dir).unwrap().receipt.passed);
        let nan = MockRunner {
            stdout: r#"{"metrics": {"ratio": NaN}}"#.into(),
        };
        assert!(!nan.run(&s, dir).unwrap().receipt.passed);
    }
}
