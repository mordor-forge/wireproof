//! Supervisor safety tests: crash/resume, transient retries, and proof that
//! no code path relaxes criteria, edits inputs or rewrites verdicts.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use super::*;
use wireproof_lean::{MockLeanVerifier, MockOutcome};
use wireproof_runner::{MockRunner, NumericRun};

const PASSING_STDOUT: &str = r#"{"metrics": {"thermal_strain": 0.0018, "stiffness_ratio_fd": 1.045, "stiffness_ratio_rel_error": 1e-12, "tip_deflection_rel_error": 1e-7}}"#;

fn example_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/thermal_beam")
}

fn copy_tree(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        let to = dst.join(&name);
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &to);
        } else {
            fs::copy(entry.path(), &to).unwrap();
        }
    }
}

/// Digest of every file under `dir` (relative path → sha256), skipping `skip`.
fn snapshot(dir: &Path, skip: &Path) -> BTreeMap<PathBuf, String> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.starts_with(skip) {
                continue;
            }
            if p.is_dir() {
                stack.push(p);
            } else {
                let rel = p.strip_prefix(dir).unwrap().to_path_buf();
                out.insert(rel, sha256_hex(&fs::read(&p).unwrap()));
            }
        }
    }
    out
}

struct Fixture {
    _tmp: tempfile::TempDir,
    base: PathBuf,
    run_dir: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().join("thermal_beam");
        copy_tree(&example_dir(), &base);
        let run_dir = base.join(".wireproof/run");
        Self {
            _tmp: tmp,
            base,
            run_dir,
        }
    }

    fn workflow(&self) -> PathBuf {
        self.base.join("workflow.toml")
    }

    fn run(
        &self,
        verifier: &dyn LeanVerifier,
        label: &str,
        runner: &dyn NumericRunner,
        options: &RunOptions,
    ) -> Result<RunState, PipelineError> {
        let services = Services {
            verifier,
            verifier_label: label.into(),
            llm: None,
            runner,
            runner_label: "mock".into(),
        };
        let mut log = Vec::new();
        let r = run_workflow(
            &self.workflow(),
            &self.run_dir,
            &services,
            options,
            &mut log,
        );
        eprintln!("{}", String::from_utf8_lossy(&log));
        r
    }

    fn run_mock(&self, options: &RunOptions) -> Result<RunState, PipelineError> {
        self.run(
            &MockLeanVerifier::always_pass(),
            "mock",
            &passing_runner(),
            options,
        )
    }

    fn state(&self) -> RunState {
        RunState::load(&self.run_dir).unwrap().unwrap()
    }
}

fn passing_runner() -> MockRunner {
    MockRunner {
        stdout: PASSING_STDOUT.into(),
    }
}

fn until(stage: Stage) -> RunOptions {
    RunOptions {
        resume: false,
        until: Some(stage),
    }
}

fn resume() -> RunOptions {
    RunOptions {
        resume: true,
        until: None,
    }
}

/// Fails with a transient error for the first `failures` calls.
struct FlakyVerifier {
    failures: Cell<u32>,
    inner: MockLeanVerifier,
}

impl LeanVerifier for FlakyVerifier {
    fn verify(
        &self,
        source: &str,
        manifest: &StatementLockManifest,
    ) -> Result<ProofCertificate, LeanError> {
        if self.failures.get() > 0 {
            self.failures.set(self.failures.get() - 1);
            return Err(LeanError::ToolUnavailable("lean: not found".into()));
        }
        self.inner.verify(source, manifest)
    }
}

#[test]
fn full_run_completes_and_never_writes_outside_the_run_dir() {
    let fx = Fixture::new();
    let before = snapshot(&fx.base, &fx.run_dir);
    let state = fx.run_mock(&RunOptions::default()).unwrap();
    assert!(state.completed(), "{:?}", state.status);
    assert_eq!(state.stage, Stage::Registered);
    assert_eq!(state.history.len(), 5);
    assert!(state.verdicts.iter().all(|v| v.passed));
    assert_eq!(
        snapshot(&fx.base, &fx.run_dir),
        before,
        "the supervisor modified an input"
    );
    let reg = Registry::open(fx.run_dir.join("registry")).unwrap();
    assert!(reg.verify().unwrap().problems.is_empty());
    // A second fresh run must not overwrite recorded verdicts.
    assert!(matches!(
        fx.run_mock(&RunOptions::default()),
        Err(PipelineError::AlreadyExists(_))
    ));
    // Resuming a completed run only re-checks integrity.
    let again = fx.run_mock(&resume()).unwrap();
    assert_eq!(again.history, state.history);
}

#[test]
fn crash_after_emit_resumes_without_rerunning_completed_stages() {
    let fx = Fixture::new();
    let paused = fx.run_mock(&until(Stage::LeanEmitted)).unwrap();
    assert_eq!(paused.stage, Stage::LeanEmitted);
    assert_eq!(paused.status, RunStatus::InProgress);
    // Simulate a crash mid-stage: a torn temp state file and an unrecorded,
    // half-written certificate.
    fs::write(fx.run_dir.join(".run_state.json.tmp-999"), "{ torn").unwrap();
    fs::write(fx.run_dir.join("certificate.json"), "{\"passed\": tr").unwrap();

    let verifier = MockLeanVerifier::always_pass();
    let state = fx
        .run(&verifier, "mock", &passing_runner(), &resume())
        .unwrap();
    assert!(state.completed(), "{:?}", state.status);
    assert_eq!(state.resumed, 1);
    assert_eq!(verifier.calls(), 1);
    // Completed transitions are kept verbatim, not re-run.
    assert_eq!(state.history[..2], paused.history[..2]);
    assert_eq!(state.history.len(), 5);
    let cert: ProofCertificate = read_json(&fx.run_dir.join("certificate.json")).unwrap();
    assert!(cert.passed);
}

#[test]
fn transient_failures_are_retried_within_budget() {
    let fx = Fixture::new();
    let flaky = FlakyVerifier {
        failures: Cell::new(2),
        inner: MockLeanVerifier::always_pass(),
    };
    let state = fx
        .run(&flaky, "mock", &passing_runner(), &RunOptions::default())
        .unwrap();
    assert!(state.completed());
    let lean = state
        .history
        .iter()
        .find(|t| t.stage == Stage::LeanVerified)
        .unwrap();
    assert_eq!(lean.attempts, 3);
}

#[test]
fn exhausted_transient_failure_is_resumable() {
    let fx = Fixture::new();
    let down = FlakyVerifier {
        failures: Cell::new(100),
        inner: MockLeanVerifier::always_pass(),
    };
    let state = fx
        .run(&down, "mock", &passing_runner(), &RunOptions::default())
        .unwrap();
    assert!(matches!(
        state.status,
        RunStatus::Failed {
            stage: Stage::LeanVerified,
            transient: true,
            ..
        }
    ));
    assert_eq!(down.failures.get(), 97, "budget is 1 + 2 retries");
    let state = fx.run_mock(&resume()).unwrap();
    assert!(state.completed());
}

#[test]
fn failing_proof_is_a_final_immutable_verdict() {
    let fx = Fixture::new();
    let failing = MockLeanVerifier::scripted(
        Vec::new(),
        MockOutcome::FailTheorem {
            theorem: "Wireproof.thermal_stiffened_beam.stiffness_ratio_ge_one".into(),
            message: "unsolved goals".into(),
        },
    );
    let state = fx
        .run(&failing, "mock", &passing_runner(), &RunOptions::default())
        .unwrap();
    assert!(matches!(
        state.status,
        RunStatus::Failed {
            stage: Stage::LeanVerified,
            transient: false,
            ..
        }
    ));
    let recorded = fs::read(fx.run_dir.join("certificate.json")).unwrap();
    assert!(state.verdicts.iter().any(|v| !v.passed));

    // Neither resuming nor a fresh run in the same directory may revisit it.
    assert!(matches!(
        fx.run_mock(&resume()),
        Err(PipelineError::FinalVerdict { .. })
    ));
    assert!(matches!(
        fx.run_mock(&RunOptions::default()),
        Err(PipelineError::AlreadyExists(_))
    ));
    assert_eq!(
        fs::read(fx.run_dir.join("certificate.json")).unwrap(),
        recorded
    );
    assert!(
        !fx.run_dir.join("registry").exists(),
        "failing evidence was registered"
    );
}

#[test]
fn forging_a_verdict_in_run_state_is_detected() {
    let fx = Fixture::new();
    let failing = MockLeanVerifier::scripted(
        Vec::new(),
        MockOutcome::FailTheorem {
            theorem: "Wireproof.thermal_stiffened_beam.rigidity_pos".into(),
            message: "boom".into(),
        },
    );
    fx.run(&failing, "mock", &passing_runner(), &RunOptions::default())
        .unwrap();
    // Attacker rewrites the state: failure becomes a pass, run "in progress".
    let mut forged = fx.state();
    forged.status = RunStatus::InProgress;
    forged.stage = Stage::LeanVerified;
    for v in &mut forged.verdicts {
        v.passed = true;
    }
    save_state(&fx.run_dir, &forged).unwrap();
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(err, PipelineError::EvidenceMismatch { .. }),
        "{err}"
    );

    // Forging the certificate too is caught by the recorded artifact digest.
    let cert_path = fx.run_dir.join("certificate.json");
    let mut cert: ProofCertificate = read_json(&cert_path).unwrap();
    cert.passed = true;
    cert.diagnostics.clear();
    fs::write(&cert_path, pretty_json(&cert).unwrap()).unwrap();
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(err, PipelineError::ArtifactTampered { .. }),
        "{err}"
    );
}

#[test]
fn tampered_artifacts_block_resume() {
    let fx = Fixture::new();
    fx.run_mock(&until(Stage::LeanVerified)).unwrap();
    let lock = fx.run_dir.join("lock.json");
    let text = fs::read_to_string(&lock).unwrap();
    fs::write(
        &lock,
        text.replace("\"format_version\": 1", "\"format_version\": 1 "),
    )
    .unwrap();
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(&err, PipelineError::ArtifactTampered { name, .. } if name == "lock"),
        "{err}"
    );
    fs::write(&lock, text).unwrap();
    fs::remove_file(fx.run_dir.join("candidate.lean")).unwrap();
    assert!(matches!(
        fx.run_mock(&resume()).unwrap_err(),
        PipelineError::ArtifactTampered { .. }
    ));
}

#[test]
fn relaxing_pass_criteria_mid_run_is_refused() {
    let fx = Fixture::new();
    fx.run_mock(&until(Stage::LeanVerified)).unwrap();
    let spec_path = fx.base.join("check_spec.json");
    let mut spec: NumericCheckSpec = read_json(&spec_path).unwrap();
    for e in &mut spec.expectations {
        e.rel_tol = e.rel_tol.map(|_| 1e9);
        e.max_bound = None;
    }
    fs::write(&spec_path, pretty_json(&spec).unwrap()).unwrap();
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(&err, PipelineError::InputChanged { path, .. } if path == "check_spec.json"),
        "{err}"
    );
    // Editing the check script or the Lean proofs is caught the same way.
    let fx = Fixture::new();
    fx.run_mock(&until(Stage::Validated)).unwrap();
    fs::write(
        fx.base.join("check_beam.py"),
        "print('{\"metrics\": {}}')\n",
    )
    .unwrap();
    assert!(matches!(
        fx.run_mock(&resume()).unwrap_err(),
        PipelineError::InputChanged { .. }
    ));
}

#[test]
fn swapping_the_verifier_mid_run_is_refused() {
    let fx = Fixture::new();
    fx.run_mock(&until(Stage::LeanEmitted)).unwrap();
    let err = fx
        .run(
            &MockLeanVerifier::always_pass(),
            "subprocess:lean",
            &passing_runner(),
            &resume(),
        )
        .unwrap_err();
    assert!(matches!(err, PipelineError::ConfigChanged { .. }), "{err}");
}

#[test]
fn statement_tampering_fails_before_lean_runs() {
    let fx = Fixture::new();
    let lean = fx.base.join("coupled_beam.lean");
    let text = fs::read_to_string(&lean).unwrap();
    let tampered = text.replace(
        "1 ≤ thermal_stiffening.D_eff D0 k eps_th / D0",
        "0 ≤ thermal_stiffening.D_eff D0 k eps_th / D0",
    );
    assert_ne!(tampered, text);
    fs::write(&lean, tampered).unwrap();
    let verifier = MockLeanVerifier::always_pass();
    let state = fx
        .run(&verifier, "mock", &passing_runner(), &RunOptions::default())
        .unwrap();
    assert!(matches!(
        state.status,
        RunStatus::Failed {
            stage: Stage::LeanEmitted,
            transient: false,
            ..
        }
    ));
    assert_eq!(verifier.calls(), 0);
    assert!(fx.run_dir.join("lock_violation.json").exists());
}

#[test]
fn numeric_failures_and_misbound_specs_are_final() {
    let fx = Fixture::new();
    let nan = MockRunner {
        stdout: PASSING_STDOUT.replace("1.045", "NaN"),
    };
    let state = fx
        .run(
            &MockLeanVerifier::always_pass(),
            "mock",
            &nan,
            &RunOptions::default(),
        )
        .unwrap();
    assert!(matches!(
        state.status,
        RunStatus::Failed {
            stage: Stage::NumericVerified,
            transient: false,
            ..
        }
    ));
    let receipt: NumericCheckReceipt = read_json(&fx.run_dir.join("receipt.json")).unwrap();
    assert!(!receipt.passed);

    let fx = Fixture::new();
    let spec_path = fx.base.join("check_spec.json");
    let mut spec: NumericCheckSpec = read_json(&spec_path).unwrap();
    spec.composition_digest = "0".repeat(64);
    fs::write(&spec_path, pretty_json(&spec).unwrap()).unwrap();
    let state = fx.run_mock(&RunOptions::default()).unwrap();
    let RunStatus::Failed { reason, .. } = &state.status else {
        panic!("misbound spec passed");
    };
    assert!(reason.contains("bound to composition"), "{reason}");
}

/// Rewrites a recorded artifact the way an attacker with write access to the
/// run directory would: the file, its recorded digest and its verdict digest.
fn reseal(fx: &Fixture, name: &str, bytes: &[u8]) {
    let mut state = fx.state();
    let a = state.artifacts.get_mut(name).unwrap();
    fs::write(fx.run_dir.join(&a.path), bytes).unwrap();
    a.sha256 = sha256_hex(bytes);
    let digest = a.sha256.clone();
    for v in state.verdicts.iter_mut().filter(|v| v.artifact == name) {
        v.sha256 = digest.clone();
    }
    save_state(&fx.run_dir, &state).unwrap();
}

#[test]
fn stage_files_outside_the_spec_dir_are_never_read() {
    for escape in ["../outside.txt", "/etc/hostname"] {
        let fx = Fixture::new();
        fs::write(fx.base.join("../outside.txt"), "host secret").unwrap();
        let spec_path = fx.base.join("check_spec.json");
        let mut spec: NumericCheckSpec = read_json(&spec_path).unwrap();
        spec.stage_files.push(escape.into());
        fs::write(&spec_path, pretty_json(&spec).unwrap()).unwrap();
        let err = fx.run_mock(&RunOptions::default()).unwrap_err();
        assert!(err.to_string().contains(escape), "{escape}: {err}");
        assert!(!fx.run_dir.exists(), "{escape}: a run was started");
    }
}

#[test]
fn artifact_paths_in_run_state_cannot_leave_the_run_dir() {
    let fx = Fixture::new();
    fx.run_mock(&until(Stage::LeanVerified)).unwrap();
    let clean = fx.state();
    // A byte-identical copy outside the run directory passes the digest check,
    // so only the path itself can give the redirection away.
    let outside = fx.run_dir.parent().unwrap().join("lock_copy.json");
    fs::copy(fx.run_dir.join("lock.json"), &outside).unwrap();
    for path in [
        "../lock_copy.json".to_string(),
        outside.to_string_lossy().into_owned(),
        "./lock.json/".to_string() + "../lock.json",
    ] {
        let mut forged = clean.clone();
        forged.artifacts.get_mut("lock").unwrap().path = path.clone();
        save_state(&fx.run_dir, &forged).unwrap();
        let err = fx.run_mock(&resume()).unwrap_err();
        assert!(
            matches!(&err, PipelineError::ArtifactTampered { name, .. } if name == "lock"),
            "{path}: {err}"
        );
    }
}

#[test]
fn swapping_the_lean_source_after_verification_is_detected() {
    let fx = Fixture::new();
    fx.run_mock(&RunOptions::default()).unwrap();
    // Replace the verified source (re-sealed), keep the passing certificate.
    let source = fs::read_to_string(fx.run_dir.join("candidate.lean")).unwrap();
    reseal(
        &fx,
        "candidate_lean",
        source.replace("grind", "sorry").as_bytes(),
    );
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(
            &err,
            PipelineError::EvidenceMismatch {
                stage: Stage::LeanVerified,
                ..
            }
        ),
        "{err}"
    );
}

#[test]
fn receipts_bound_to_another_composition_are_rejected() {
    // Forged after the fact: the receipt names another composition.
    let fx = Fixture::new();
    fx.run_mock(&RunOptions::default()).unwrap();
    let mut receipt: NumericCheckReceipt = read_json(&fx.run_dir.join("receipt.json")).unwrap();
    receipt.composition_digest = "0".repeat(64);
    reseal(&fx, "receipt", pretty_json(&receipt).unwrap().as_bytes());
    let err = fx.run_mock(&resume()).unwrap_err();
    assert!(
        matches!(
            &err,
            PipelineError::EvidenceMismatch {
                stage: Stage::NumericVerified,
                ..
            }
        ),
        "{err}"
    );

    // Returned by the runner: a receipt for another composition is no evidence.
    struct Misbinding(MockRunner);
    impl NumericRunner for Misbinding {
        fn run(&self, spec: &NumericCheckSpec, base: &Path) -> Result<NumericRun, RunnerError> {
            let mut run = self.0.run(spec, base)?;
            run.receipt.composition_digest = "0".repeat(64);
            Ok(run)
        }
    }
    let fx = Fixture::new();
    let state = fx
        .run(
            &MockLeanVerifier::always_pass(),
            "mock",
            &Misbinding(passing_runner()),
            &RunOptions::default(),
        )
        .unwrap();
    let RunStatus::Failed {
        stage, transient, ..
    } = &state.status
    else {
        panic!("misbound receipt accepted: {:?}", state.status);
    };
    assert_eq!((*stage, *transient), (Stage::NumericVerified, false));
    assert!(!fx.run_dir.join("receipt.json").exists());
}
