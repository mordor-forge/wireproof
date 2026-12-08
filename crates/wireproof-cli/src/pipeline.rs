//! Checkpointed workflow state machine (`wireproof run`).
//!
//! `Pending → Validated → LeanEmitted → LeanVerified → NumericVerified →
//! Registered`, or `Failed { stage, reason, transient }`.
//!
//! **Supervisor safety boundary.** The supervisor only ever:
//! * writes inside the run directory (artifacts first, then `run_state.json`,
//!   each atomically via temp file + rename);
//! * retries *transient* failures (tool missing, timeout, sandbox I/O) within
//!   a fixed budget;
//! * resumes from the last completed stage.
//!
//! It has no code path that edits inputs (compositions, Lean sources, check
//! specs, check scripts), relaxes pass criteria or rewrites a recorded
//! verdict. On resume it re-hashes every input and every recorded artifact
//! and refuses to continue if anything changed, if the verifier or runner
//! configuration differs, or if the run already ended with a final verdict.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write;
use std::path::{Component, Path, PathBuf};

use serde::{Deserialize, Serialize};
use wireproof_core::graph::{Composition, validate_composition};
use wireproof_core::mutation::{MutationPlan, apply_plan};
use wireproof_core::receipts::{DiagnosticSeverity, NumericCheckReceipt, ProofCertificate};
use wireproof_core::registry::Registry;
use wireproof_core::time::utc_now_rfc3339;
use wireproof_core::{render_svg, sha256_hex};
use wireproof_lean::{
    LeanError, LeanVerifier, RepairConfig, StatementLockManifest, emit_lean, repair_proofs,
    verify_statement_lock,
};
use wireproof_llm::LlmClient;
use wireproof_runner::spec::check_relative;
use wireproof_runner::{NumericCheckSpec, NumericRunner, RunnerError};

use crate::CliError;
use crate::io::{file_digest, parent_dir, pretty_json, read_bytes, read_json, write_atomic};
use crate::workflow::{Workflow, resolve};

/// State file name inside the run directory.
pub const STATE_FILE: &str = "run_state.json";
/// Current `run_state.json` format.
pub const FORMAT_VERSION: u32 = 1;

/// Pipeline stages in order.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize, clap::ValueEnum,
)]
#[serde(rename_all = "snake_case")]
#[value(rename_all = "snake_case")]
pub enum Stage {
    /// Nothing done yet.
    Pending,
    /// Composition built and statically validated.
    Validated,
    /// Lean module and statement lock emitted.
    LeanEmitted,
    /// Proofs checked by the Lean verifier.
    LeanVerified,
    /// Numeric check passed (or none configured).
    NumericVerified,
    /// Results stored in the content-addressed registry.
    Registered,
}

impl Stage {
    /// The following stage.
    pub fn next(self) -> Option<Self> {
        match self {
            Self::Pending => Some(Self::Validated),
            Self::Validated => Some(Self::LeanEmitted),
            Self::LeanEmitted => Some(Self::LeanVerified),
            Self::LeanVerified => Some(Self::NumericVerified),
            Self::NumericVerified => Some(Self::Registered),
            Self::Registered => None,
        }
    }

    /// snake_case name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Pending => "pending",
            Self::Validated => "validated",
            Self::LeanEmitted => "lean_emitted",
            Self::LeanVerified => "lean_verified",
            Self::NumericVerified => "numeric_verified",
            Self::Registered => "registered",
        }
    }
}

/// Overall run status.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum RunStatus {
    /// Stopped between stages (paused with `--until` or crashed).
    InProgress,
    /// Every stage completed.
    Completed,
    /// A stage could not be completed.
    Failed {
        /// Stage that was being attempted.
        stage: Stage,
        /// Why.
        reason: String,
        /// Transient failures may be resumed; final verdicts may not.
        transient: bool,
    },
}

/// A file written by the run, bound by digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Artifact {
    /// File name inside the run directory (never a path: see [`artifact_file`]).
    pub path: String,
    /// SHA-256 of the bytes.
    pub sha256: String,
}

/// An immutable pass/fail record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Verdict {
    /// Stage that produced it.
    pub stage: Stage,
    /// Outcome.
    pub passed: bool,
    /// Artifact holding the evidence.
    pub artifact: String,
    /// Digest of that artifact when the verdict was recorded.
    pub sha256: String,
    /// One-line summary.
    pub summary: String,
    /// When it was recorded.
    pub recorded_at_utc: String,
}

/// One completed transition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Transition {
    /// Stage reached.
    pub stage: Stage,
    /// Attempts it took (transient retries included).
    pub attempts: u32,
    /// Details.
    pub note: String,
    /// When.
    pub at_utc: String,
}

/// Verifier/runner identity; must not change across resumes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunConfig {
    /// e.g. `mock` or `subprocess:lean`.
    pub lean_verifier: String,
    /// e.g. `subprocess`.
    pub numeric_runner: String,
    /// Whether an LLM proof-repair client was configured.
    pub proof_repair: bool,
    /// Transient retry budget per stage.
    pub max_transient_retries: u32,
}

/// Persisted run state (`run_state.json`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunState {
    /// Format version.
    pub format_version: u32,
    /// Workflow name.
    pub workflow: String,
    /// Verifier/runner identity.
    pub config: RunConfig,
    /// SHA-256 of every input file, keyed by path relative to the workflow.
    pub inputs: BTreeMap<String, String>,
    /// Last completed stage.
    pub stage: Stage,
    /// Overall status.
    pub status: RunStatus,
    /// Digest of the composition under verification.
    pub composition_digest: Option<String>,
    /// Recorded artifacts by name.
    pub artifacts: BTreeMap<String, Artifact>,
    /// Append-only verdicts.
    pub verdicts: Vec<Verdict>,
    /// Completed transitions.
    pub history: Vec<Transition>,
    /// How many times the run was resumed.
    pub resumed: u32,
}

impl RunState {
    /// Loads `run_state.json` from `run_dir`, if present.
    pub fn load(run_dir: &Path) -> Result<Option<Self>, CliError> {
        let p = run_dir.join(STATE_FILE);
        if !p.exists() {
            return Ok(None);
        }
        read_json(&p).map(Some)
    }

    /// Whether the run passed every stage.
    pub fn completed(&self) -> bool {
        self.status == RunStatus::Completed
    }
}

/// Errors that stop the supervisor without a state transition.
#[derive(Debug, thiserror::Error)]
pub enum PipelineError {
    /// Configuration or I/O error.
    #[error(transparent)]
    Cli(#[from] CliError),
    /// A fresh run was requested where one exists.
    #[error("a run already exists in {0}; pass --resume or choose another --run-dir")]
    AlreadyExists(PathBuf),
    /// `--resume` without a run.
    #[error("no run to resume in {0}")]
    NothingToResume(PathBuf),
    /// Unsupported state file.
    #[error("unsupported run_state format {0}")]
    Format(u32),
    /// An input changed after the run started.
    #[error(
        "input `{path}` changed since the run started (sha256 {expected} -> {actual}); recorded verdicts are bound to the original inputs, start a new run directory"
    )]
    InputChanged {
        /// Input path.
        path: String,
        /// Recorded digest.
        expected: String,
        /// Current digest.
        actual: String,
    },
    /// A recorded artifact was modified or removed.
    #[error("artifact `{name}` ({path}) no longer matches its recorded digest; refusing to resume")]
    ArtifactTampered {
        /// Artifact name.
        name: String,
        /// Path in the run directory.
        path: String,
    },
    /// The verifier/runner configuration differs from the recorded one.
    #[error(
        "run was started with {recorded:?}, now {current:?}; the verifier configuration cannot change mid-run"
    )]
    ConfigChanged {
        /// Recorded configuration.
        recorded: Box<RunConfig>,
        /// Current configuration.
        current: Box<RunConfig>,
    },
    /// A recorded verdict disagrees with its evidence.
    #[error("recorded verdict for stage `{}` is not supported by its evidence: {detail}", .stage.name())]
    EvidenceMismatch {
        /// Stage of the verdict.
        stage: Stage,
        /// What disagrees.
        detail: String,
    },
    /// The run already ended with a final verdict.
    #[error(
        "run ended with a final verdict at stage `{}`: {reason}\nverdicts are immutable; fix the inputs and start a new run directory",
        .stage.name()
    )]
    FinalVerdict {
        /// Failed stage.
        stage: Stage,
        /// Recorded reason.
        reason: String,
    },
}

/// External services the supervisor drives (all behind traits).
pub struct Services<'a> {
    /// Lean verifier.
    pub verifier: &'a dyn LeanVerifier,
    /// Recorded verifier identity.
    pub verifier_label: String,
    /// Optional proof-repair LLM.
    pub llm: Option<&'a dyn LlmClient>,
    /// Numeric check runner.
    pub runner: &'a dyn NumericRunner,
    /// Recorded runner identity.
    pub runner_label: String,
}

impl std::fmt::Debug for Services<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Services")
            .field("verifier", &self.verifier_label)
            .field("llm", &self.llm.is_some())
            .field("runner", &self.runner_label)
            .finish()
    }
}

/// Run options.
#[derive(Debug, Clone, Default)]
pub struct RunOptions {
    /// Continue an existing run.
    pub resume: bool,
    /// Stop after this stage (pause / crash simulation).
    pub until: Option<Stage>,
}

enum StepError {
    Transient(String),
    Final(String),
}

impl From<CliError> for StepError {
    fn from(e: CliError) -> Self {
        // Run-directory I/O is retryable; nothing about it is a verdict.
        Self::Transient(e.to_string())
    }
}

struct Ctx<'a, 'w> {
    workflow: &'a Workflow,
    base_dir: &'a Path,
    run_dir: &'a Path,
    services: &'a Services<'a>,
    log: &'w mut dyn Write,
}

/// Runs (or resumes) `workflow_path` in `run_dir`.
pub fn run_workflow(
    workflow_path: &Path,
    run_dir: &Path,
    services: &Services<'_>,
    options: &RunOptions,
    log: &mut dyn Write,
) -> Result<RunState, PipelineError> {
    let workflow = Workflow::load(workflow_path)?;
    let base_dir = parent_dir(workflow_path).to_path_buf();
    let inputs = input_digests(&workflow, workflow_path, &base_dir)?;
    let config = RunConfig {
        lean_verifier: services.verifier_label.clone(),
        numeric_runner: services.runner_label.clone(),
        proof_repair: services.llm.is_some() && workflow.repair.is_some(),
        max_transient_retries: workflow.supervisor.max_transient_retries,
    };

    let existing = RunState::load(run_dir)?;
    let mut state = match (existing, options.resume) {
        (Some(_), false) => return Err(PipelineError::AlreadyExists(run_dir.to_path_buf())),
        (None, true) => return Err(PipelineError::NothingToResume(run_dir.to_path_buf())),
        (None, false) => {
            let state = RunState {
                format_version: FORMAT_VERSION,
                workflow: workflow.name.clone(),
                config,
                inputs,
                stage: Stage::Pending,
                status: RunStatus::InProgress,
                composition_digest: None,
                artifacts: BTreeMap::new(),
                verdicts: Vec::new(),
                history: Vec::new(),
                resumed: 0,
            };
            save_state(run_dir, &state)?;
            state
        }
        (Some(mut state), true) => {
            check_integrity(&state, &inputs, &config, run_dir)?;
            check_evidence(&state, &workflow, &base_dir, run_dir)?;
            match state.status.clone() {
                RunStatus::Completed => {
                    let _ = writeln!(log, "run already completed; integrity verified");
                    return Ok(state);
                }
                RunStatus::Failed {
                    stage,
                    reason,
                    transient: false,
                } => return Err(PipelineError::FinalVerdict { stage, reason }),
                RunStatus::Failed {
                    transient: true, ..
                }
                | RunStatus::InProgress => {}
            }
            state.status = RunStatus::InProgress;
            state.resumed += 1;
            let _ = writeln!(
                log,
                "resuming after `{}` (integrity of {} input(s) and {} artifact(s) verified)",
                state.stage.name(),
                state.inputs.len(),
                state.artifacts.len()
            );
            save_state(run_dir, &state)?;
            state
        }
    };

    let mut ctx = Ctx {
        workflow: &workflow,
        base_dir: &base_dir,
        run_dir,
        services,
        log,
    };
    let budget = state.config.max_transient_retries;
    while let Some(next) = state.stage.next() {
        if options.until.is_some_and(|u| state.stage >= u) {
            let _ = writeln!(
                ctx.log,
                "stopping after `{}` as requested",
                state.stage.name()
            );
            return Ok(state);
        }
        let mut attempts = 0;
        loop {
            attempts += 1;
            match ctx.execute(next, &mut state) {
                Ok(note) => {
                    let _ = writeln!(ctx.log, "[{}] {note}", next.name());
                    state.stage = next;
                    state.history.push(Transition {
                        stage: next,
                        attempts,
                        note,
                        at_utc: utc_now_rfc3339(),
                    });
                    if next == Stage::Registered {
                        state.status = RunStatus::Completed;
                    }
                    save_state(run_dir, &state)?;
                    break;
                }
                Err(StepError::Transient(reason)) if attempts <= budget => {
                    let _ = writeln!(
                        ctx.log,
                        "[{}] transient failure (attempt {attempts}/{}): {reason}",
                        next.name(),
                        budget + 1
                    );
                }
                Err(StepError::Transient(reason)) => {
                    let _ = writeln!(ctx.log, "[{}] failed (transient): {reason}", next.name());
                    state.status = RunStatus::Failed {
                        stage: next,
                        reason,
                        transient: true,
                    };
                    save_state(run_dir, &state)?;
                    return Ok(state);
                }
                Err(StepError::Final(reason)) => {
                    let _ = writeln!(ctx.log, "[{}] FAILED: {reason}", next.name());
                    state.status = RunStatus::Failed {
                        stage: next,
                        reason,
                        transient: false,
                    };
                    save_state(run_dir, &state)?;
                    return Ok(state);
                }
            }
        }
    }
    Ok(state)
}

fn save_state(run_dir: &Path, state: &RunState) -> Result<(), CliError> {
    write_atomic(&run_dir.join(STATE_FILE), pretty_json(state)?.as_bytes())
}

fn input_digests(
    workflow: &Workflow,
    workflow_path: &Path,
    base: &Path,
) -> Result<BTreeMap<String, String>, CliError> {
    let mut map = BTreeMap::new();
    let wf_name = workflow_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "workflow.toml".into());
    map.insert(wf_name, file_digest(workflow_path)?);
    for rel in workflow.input_files() {
        map.insert(rel.clone(), file_digest(&resolve(base, &rel))?);
    }
    if let Some(numeric) = &workflow.numeric {
        let spec_path = resolve(base, &numeric.spec);
        let spec: NumericCheckSpec = read_json(&spec_path)?;
        let spec_dir = parent_dir(&spec_path);
        let prefix = Path::new(&numeric.spec)
            .parent()
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_default();
        for f in &spec.stage_files {
            check_relative(f).map_err(|reason| {
                CliError::Usage(format!(
                    "check spec `{}`: stage file `{f}`: {reason}",
                    numeric.spec
                ))
            })?;
            let key = if prefix.is_empty() {
                f.clone()
            } else {
                format!("{prefix}/{f}")
            };
            map.insert(key, file_digest(&spec_dir.join(f))?);
        }
    }
    Ok(map)
}

/// Where a recorded artifact lives. The supervisor only ever records plain
/// file names directly inside the run directory, so any other path in
/// `run_state.json` was tampered with and is never opened.
fn artifact_file(run_dir: &Path, name: &str, a: &Artifact) -> Result<PathBuf, PipelineError> {
    let mut parts = Path::new(&a.path).components();
    match (parts.next(), parts.next()) {
        (Some(Component::Normal(_)), None) => Ok(run_dir.join(&a.path)),
        _ => Err(PipelineError::ArtifactTampered {
            name: name.to_string(),
            path: a.path.clone(),
        }),
    }
}

fn check_integrity(
    state: &RunState,
    inputs: &BTreeMap<String, String>,
    config: &RunConfig,
    run_dir: &Path,
) -> Result<(), PipelineError> {
    if state.format_version != FORMAT_VERSION {
        return Err(PipelineError::Format(state.format_version));
    }
    if &state.config != config {
        return Err(PipelineError::ConfigChanged {
            recorded: Box::new(state.config.clone()),
            current: Box::new(config.clone()),
        });
    }
    for (path, expected) in &state.inputs {
        let actual = inputs
            .get(path)
            .cloned()
            .unwrap_or_else(|| "missing".into());
        if &actual != expected {
            return Err(PipelineError::InputChanged {
                path: path.clone(),
                expected: expected.clone(),
                actual,
            });
        }
    }
    if let Some(path) = inputs.keys().find(|k| !state.inputs.contains_key(*k)) {
        return Err(PipelineError::InputChanged {
            path: path.clone(),
            expected: "absent".into(),
            actual: inputs[path].clone(),
        });
    }
    for (name, a) in &state.artifacts {
        let ok = file_digest(&artifact_file(run_dir, name, a)?).is_ok_and(|d| d == a.sha256);
        if !ok {
            return Err(PipelineError::ArtifactTampered {
                name: name.clone(),
                path: a.path.clone(),
            });
        }
    }
    for v in &state.verdicts {
        let bound = state
            .artifacts
            .get(&v.artifact)
            .is_some_and(|a| a.sha256 == v.sha256);
        if !bound {
            return Err(PipelineError::ArtifactTampered {
                name: v.artifact.clone(),
                path: format!("verdict for stage `{}`", v.stage.name()),
            });
        }
    }
    Ok(())
}

fn evidence<T: serde::de::DeserializeOwned>(
    state: &RunState,
    run_dir: &Path,
    name: &str,
    stage: Stage,
) -> Result<T, PipelineError> {
    let mismatch = |detail: String| PipelineError::EvidenceMismatch { stage, detail };
    let a = state
        .artifacts
        .get(name)
        .ok_or_else(|| mismatch(format!("artifact `{name}` was never recorded")))?;
    read_json(&artifact_file(run_dir, name, a)?).map_err(|e| mismatch(e.to_string()))
}

/// Re-derives every verdict from its evidence so that editing
/// `run_state.json` cannot turn a failure into a pass.
fn check_evidence(
    state: &RunState,
    workflow: &Workflow,
    base_dir: &Path,
    run_dir: &Path,
) -> Result<(), PipelineError> {
    let mismatch = |stage: Stage, detail: &str| PipelineError::EvidenceMismatch {
        stage,
        detail: detail.to_string(),
    };
    for v in &state.verdicts {
        let actual = match v.artifact.as_str() {
            "validation" => {
                evidence::<wireproof_core::ValidationReport>(state, run_dir, "validation", v.stage)?
                    .ok
            }
            "certificate" => {
                evidence::<ProofCertificate>(state, run_dir, "certificate", v.stage)?.passed
            }
            "receipt" => {
                evidence::<NumericCheckReceipt>(state, run_dir, "receipt", v.stage)?.passed
            }
            "lock_violation" => false,
            other => return Err(mismatch(v.stage, &format!("unknown evidence `{other}`"))),
        };
        if actual != v.passed {
            return Err(mismatch(
                v.stage,
                "recorded pass/fail differs from the evidence",
            ));
        }
    }
    let passed = |stage: Stage| state.verdicts.iter().any(|v| v.stage == stage && v.passed);
    if state.stage >= Stage::Validated {
        let report: wireproof_core::ValidationReport =
            evidence(state, run_dir, "validation", Stage::Validated)?;
        if !report.ok || !passed(Stage::Validated) {
            return Err(mismatch(Stage::Validated, "composition did not validate"));
        }
        if Some(&report.composition_digest) != state.composition_digest.as_ref() {
            return Err(mismatch(
                Stage::Validated,
                "validated a different composition",
            ));
        }
    }
    if state.stage >= Stage::LeanVerified {
        let cert: ProofCertificate = evidence(state, run_dir, "certificate", Stage::LeanVerified)?;
        let lock: StatementLockManifest = evidence(state, run_dir, "lock", Stage::LeanVerified)?;
        if !cert.passed || !passed(Stage::LeanVerified) {
            return Err(mismatch(Stage::LeanVerified, "proofs did not verify"));
        }
        if cert.statement_lock_digest != lock.digest()
            || Some(&cert.composition_digest) != state.composition_digest.as_ref()
        {
            return Err(mismatch(
                Stage::LeanVerified,
                "certificate is bound to another lock or composition",
            ));
        }
        // The certificate covers the repaired source if repair succeeded,
        // otherwise the candidate; the artifact digests are already checked
        // against the bytes on disk.
        let source = state
            .artifacts
            .get("verified_lean")
            .or_else(|| state.artifacts.get("candidate_lean"));
        if source.is_none_or(|a| a.sha256 != cert.source_digest) {
            return Err(mismatch(
                Stage::LeanVerified,
                "certificate is bound to another Lean source",
            ));
        }
    }
    if state.stage >= Stage::NumericVerified {
        if let Some(numeric) = &workflow.numeric {
            let receipt: NumericCheckReceipt =
                evidence(state, run_dir, "receipt", Stage::NumericVerified)?;
            let spec: NumericCheckSpec = read_json(&resolve(base_dir, &numeric.spec))?;
            if !receipt.passed || !passed(Stage::NumericVerified) {
                return Err(mismatch(
                    Stage::NumericVerified,
                    "numeric check did not pass",
                ));
            }
            if receipt.spec_digest != spec.digest() {
                return Err(mismatch(
                    Stage::NumericVerified,
                    "receipt is bound to another check spec",
                ));
            }
            if Some(&receipt.composition_digest) != state.composition_digest.as_ref() {
                return Err(mismatch(
                    Stage::NumericVerified,
                    "receipt is bound to another composition",
                ));
            }
        }
    }
    Ok(())
}

fn summarize_errors(cert: &ProofCertificate) -> String {
    let errors: Vec<String> = cert
        .diagnostics
        .iter()
        .filter(|d| d.severity == DiagnosticSeverity::Error)
        .take(3)
        .map(|d| {
            let first = d.message.lines().next().unwrap_or_default();
            format!("{}:{}: {first}", d.line, d.column)
        })
        .collect();
    if errors.is_empty() {
        "verifier reported failure".into()
    } else {
        errors.join("; ")
    }
}

impl Ctx<'_, '_> {
    fn record(
        &self,
        state: &mut RunState,
        name: &str,
        file: &str,
        bytes: &[u8],
    ) -> Result<String, CliError> {
        write_atomic(&self.run_dir.join(file), bytes)?;
        let sha256 = sha256_hex(bytes);
        state.artifacts.insert(
            name.to_string(),
            Artifact {
                path: file.to_string(),
                sha256: sha256.clone(),
            },
        );
        Ok(sha256)
    }

    fn record_json<T: Serialize>(
        &self,
        state: &mut RunState,
        name: &str,
        file: &str,
        value: &T,
    ) -> Result<String, CliError> {
        self.record(state, name, file, pretty_json(value)?.as_bytes())
    }

    fn verdict(state: &mut RunState, stage: Stage, passed: bool, artifact: &str, summary: String) {
        let sha256 = state
            .artifacts
            .get(artifact)
            .map(|a| a.sha256.clone())
            .unwrap_or_default();
        state.verdicts.push(Verdict {
            stage,
            passed,
            artifact: artifact.to_string(),
            sha256,
            summary,
            recorded_at_utc: utc_now_rfc3339(),
        });
    }

    /// Reads a recorded artifact, re-checking its digest.
    fn artifact(&self, state: &RunState, name: &str) -> Result<Vec<u8>, StepError> {
        let a = state
            .artifacts
            .get(name)
            .ok_or_else(|| StepError::Final(format!("artifact `{name}` was never recorded")))?;
        let path =
            artifact_file(self.run_dir, name, a).map_err(|e| StepError::Final(e.to_string()))?;
        let bytes = read_bytes(&path)?;
        if sha256_hex(&bytes) != a.sha256 {
            return Err(StepError::Final(format!(
                "artifact `{name}` changed on disk; refusing to continue"
            )));
        }
        Ok(bytes)
    }

    fn artifact_json<T: serde::de::DeserializeOwned>(
        &self,
        state: &RunState,
        name: &str,
    ) -> Result<T, StepError> {
        serde_json::from_slice(&self.artifact(state, name)?)
            .map_err(|e| StepError::Final(format!("artifact `{name}` is not valid JSON: {e}")))
    }

    fn input(&self, rel: &str) -> PathBuf {
        resolve(self.base_dir, rel)
    }

    fn execute(&mut self, stage: Stage, state: &mut RunState) -> Result<String, StepError> {
        match stage {
            Stage::Pending => Ok(String::new()),
            Stage::Validated => self.validate(state),
            Stage::LeanEmitted => self.emit(state),
            Stage::LeanVerified => self.verify(state),
            Stage::NumericVerified => self.numeric(state),
            Stage::Registered => self.register(state),
        }
    }

    fn validate(&mut self, state: &mut RunState) -> Result<String, StepError> {
        let src = &self.workflow.composition;
        let (comp, diff) = if let Some(file) = &src.file {
            let comp: Composition =
                read_json(&self.input(file)).map_err(|e| StepError::Final(e.to_string()))?;
            (comp, None)
        } else {
            let parents: Vec<Composition> = src
                .parents
                .iter()
                .map(|p| read_json(&self.input(p)))
                .collect::<Result<_, _>>()
                .map_err(|e| StepError::Final(e.to_string()))?;
            let plan_path = self.input(src.mutation.as_deref().unwrap_or_default());
            let plan: MutationPlan =
                read_json(&plan_path).map_err(|e| StepError::Final(e.to_string()))?;
            let refs: Vec<&Composition> = parents.iter().collect();
            let (child, diff) = apply_plan(&refs, &plan)
                .map_err(|e| StepError::Final(format!("mutation failed: {e}")))?;
            (child, Some(diff))
        };
        let digest = comp.content_digest();
        let report = validate_composition(&comp);
        self.record_json(state, "validation", "validation.json", &report)?;
        if !report.ok {
            let codes: Vec<String> = report
                .issues
                .iter()
                .filter(|i| i.severity == wireproof_core::Severity::Error)
                .map(|i| format!("{:?}: {}", i.code, i.message))
                .take(5)
                .collect();
            let summary = format!(
                "{} validation error(s): {}",
                report.error_count,
                codes.join("; ")
            );
            Self::verdict(
                state,
                Stage::Validated,
                false,
                "validation",
                summary.clone(),
            );
            return Err(StepError::Final(summary));
        }
        self.record_json(state, "composition", "composition.json", &comp)?;
        if let Some(d) = &diff {
            self.record_json(state, "diff", "diff.json", d)?;
        }
        self.record(
            state,
            "diagram",
            "diagram.svg",
            render_svg(&comp, diff.as_ref()).as_bytes(),
        )?;
        state.composition_digest = Some(digest.clone());
        let summary = format!(
            "composition `{}` sha256:{digest} valid ({} warning(s))",
            comp.id, report.warning_count
        );
        Self::verdict(state, Stage::Validated, true, "validation", summary.clone());
        Ok(summary)
    }

    fn emit(&mut self, state: &mut RunState) -> Result<String, StepError> {
        let comp: Composition = self.artifact_json(state, "composition")?;
        let emitted = emit_lean(&comp).map_err(|e| StepError::Final(format!("emit: {e}")))?;
        self.record(
            state,
            "emitted_lean",
            "emitted.lean",
            emitted.source.as_bytes(),
        )?;
        self.record_json(state, "lock", "lock.json", &emitted.manifest)?;
        let (candidate, origin) = match &self.workflow.lean.source {
            Some(rel) => (
                crate::io::read_text(&self.input(rel))
                    .map_err(|e| StepError::Final(e.to_string()))?,
                rel.clone(),
            ),
            None => (emitted.source.clone(), "emitted defaults".into()),
        };
        if let Err(v) = verify_statement_lock(&emitted.manifest, &candidate) {
            self.record_json(state, "lock_violation", "lock_violation.json", &v)?;
            let summary = format!("`{origin}` breaks the statement lock: {v}");
            Self::verdict(
                state,
                Stage::LeanEmitted,
                false,
                "lock_violation",
                summary.clone(),
            );
            return Err(StepError::Final(summary));
        }
        self.record(
            state,
            "candidate_lean",
            "candidate.lean",
            candidate.as_bytes(),
        )?;
        Ok(format!(
            "{} theorem(s) locked (lock sha256:{}), candidate from {origin}",
            emitted.manifest.theorems.len(),
            emitted.manifest.digest()
        ))
    }

    fn verify(&mut self, state: &mut RunState) -> Result<String, StepError> {
        let manifest: StatementLockManifest = self.artifact_json(state, "lock")?;
        let source = String::from_utf8(self.artifact(state, "candidate_lean")?)
            .map_err(|_| StepError::Final("candidate.lean is not UTF-8".into()))?;
        let verifier = self.services.verifier;
        let lean_err = |e: LeanError| {
            if e.is_transient() {
                StepError::Transient(e.to_string())
            } else {
                StepError::Final(e.to_string())
            }
        };
        let mut cert = verifier.verify(&source, &manifest).map_err(lean_err)?;
        let mut final_source = source;
        let mut note = String::new();
        if let (false, Some(llm), Some(repair)) =
            (cert.passed, self.services.llm, &self.workflow.repair)
        {
            let config = RepairConfig {
                max_attempts: repair.max_attempts,
                ..RepairConfig::default()
            };
            let res = repair_proofs(verifier, llm, &final_source, &manifest, cert, &config)
                .map_err(lean_err)?;
            self.record_json(state, "repair_trace", "repair_trace.json", &res.trace)?;
            let _ = write!(note, "repair: {:?}; ", res.trace.outcome);
            if res.passed() {
                self.record(
                    state,
                    "verified_lean",
                    "verified.lean",
                    res.source.as_bytes(),
                )?;
            }
            final_source = res.source;
            cert = res.certificate;
        }
        let binds = Some(&cert.composition_digest) == state.composition_digest.as_ref()
            && cert.statement_lock_digest == manifest.digest()
            && cert.source_digest == sha256_hex(final_source.as_bytes());
        if !binds {
            return Err(StepError::Final(
                "certificate does not bind to this composition, lock and source".into(),
            ));
        }
        self.record_json(state, "certificate", "certificate.json", &cert)?;
        let summary = if cert.passed {
            format!(
                "{} theorem(s) verified by {} ({})",
                cert.theorems.len(),
                cert.verifier,
                cert.lean_version
            )
        } else {
            format!("proofs failed: {}", summarize_errors(&cert))
        };
        Self::verdict(
            state,
            Stage::LeanVerified,
            cert.passed,
            "certificate",
            summary.clone(),
        );
        if !cert.passed {
            return Err(StepError::Final(summary));
        }
        Ok(format!("{note}{summary}"))
    }

    fn numeric(&mut self, state: &mut RunState) -> Result<String, StepError> {
        let Some(numeric) = &self.workflow.numeric else {
            return Ok("no numeric check configured".into());
        };
        let spec_path = self.input(&numeric.spec);
        let spec: NumericCheckSpec =
            read_json(&spec_path).map_err(|e| StepError::Final(e.to_string()))?;
        if Some(&spec.composition_digest) != state.composition_digest.as_ref() {
            let summary = format!(
                "check `{}` is bound to composition sha256:{}, but this run verifies sha256:{}",
                spec.id,
                spec.composition_digest,
                state.composition_digest.as_deref().unwrap_or("?")
            );
            return Err(StepError::Final(summary));
        }
        let spec_dir = parent_dir(&spec_path);
        let run = self
            .services
            .runner
            .run(&spec, spec_dir)
            .map_err(|e| match e {
                RunnerError::Io(_) | RunnerError::Spawn { .. } => {
                    StepError::Transient(e.to_string())
                }
                RunnerError::InvalidSpec(_) | RunnerError::Stage { .. } => {
                    StepError::Final(e.to_string())
                }
            })?;
        let receipt: NumericCheckReceipt = run.receipt;
        if receipt.spec_digest != spec.digest()
            || Some(&receipt.composition_digest) != state.composition_digest.as_ref()
        {
            return Err(StepError::Final(
                "receipt does not bind to the check spec and composition".into(),
            ));
        }
        self.record(
            state,
            "numeric_stdout",
            "numeric_stdout.txt",
            run.stdout.as_bytes(),
        )?;
        self.record(
            state,
            "numeric_stderr",
            "numeric_stderr.txt",
            run.stderr.as_bytes(),
        )?;
        self.record_json(state, "receipt", "receipt.json", &receipt)?;
        let table: Vec<String> = receipt
            .metrics
            .iter()
            .map(|m| {
                format!(
                    "{}={} ({})",
                    m.metric,
                    m.observed_raw,
                    if m.passed { "ok" } else { "FAIL" }
                )
            })
            .collect();
        let summary = match &receipt.failure {
            None => format!("check `{}` passed: {}", receipt.check_id, table.join(", ")),
            Some(f) => format!("check `{}` failed: {f}", receipt.check_id),
        };
        Self::verdict(
            state,
            Stage::NumericVerified,
            receipt.passed,
            "receipt",
            summary.clone(),
        );
        if !receipt.passed {
            return Err(StepError::Final(summary));
        }
        Ok(summary)
    }

    fn register(&mut self, state: &mut RunState) -> Result<String, StepError> {
        let comp: Composition = self.artifact_json(state, "composition")?;
        let cert: ProofCertificate = self.artifact_json(state, "certificate")?;
        let receipt: Option<NumericCheckReceipt> = if state.artifacts.contains_key("receipt") {
            Some(self.artifact_json(state, "receipt")?)
        } else {
            None
        };
        // Defense in depth: only passing evidence is ever registered.
        if !cert.passed || receipt.as_ref().is_some_and(|r| !r.passed) {
            return Err(StepError::Final(
                "refusing to register failing evidence".into(),
            ));
        }
        let registry = Registry::open_or_init(self.run_dir.join("registry"))
            .map_err(|e| StepError::Transient(e.to_string()))?;
        let reg = |e: wireproof_core::CoreError| StepError::Transient(e.to_string());
        let mut entries = Vec::new();
        for map in comp.maps.values() {
            entries.push(registry.put(map).map_err(reg)?);
        }
        entries.push(registry.put(&comp).map_err(reg)?);
        entries.push(registry.put(&cert).map_err(reg)?);
        if let Some(r) = &receipt {
            entries.push(registry.put(r).map_err(reg)?);
        }
        self.record_json(state, "registered", "registered.json", &entries)?;
        Ok(format!(
            "{} object(s) stored in {}",
            entries.len(),
            registry.root().display()
        ))
    }
}

#[cfg(test)]
mod tests;
