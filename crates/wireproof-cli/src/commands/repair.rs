//! `wireproof repair`: the bounded, statement-locked proof-repair loop.

use std::cell::Cell;
use std::io::Write;
use std::path::PathBuf;
use std::time::Duration;

use serde::Serialize;
use wireproof_core::graph::Composition;
use wireproof_core::receipts::ProofCertificate;
use wireproof_lean::{
    AttemptOutcome, LeanError, LeanVerifier, MockLeanVerifier, MockOutcome, RepairConfig,
    RepairOutcome, RepairTrace, StatementLockManifest, SubprocessLeanVerifier, emit_lean,
    repair_proofs, verify_statement_lock,
};

use super::extract::LlmArgs;
use super::{json_out, resolve_lean_bin, w};
use crate::io::{read_json, read_text, write_atomic, write_json};
use crate::{CliError, Outcome};

/// Arguments of `wireproof repair`.
#[derive(Debug, Clone)]
pub struct RepairArgs {
    /// Composition JSON (defines the locked statements).
    pub composition: PathBuf,
    /// Lean file to repair (defaults to the emitted module).
    pub lean_file: Option<PathBuf>,
    /// Where the verified source is written (only when it passes).
    pub out: PathBuf,
    /// Where the repair trace is written (always, once the loop ran).
    pub trace_out: Option<PathBuf>,
    /// Repair rounds.
    pub max_attempts: u32,
    /// Offline mock: the first theorem fails once, then everything passes.
    pub mock_fail_then_pass: bool,
    /// Lean binary.
    pub lean: Option<String>,
    /// Lake project.
    pub lake_project: Option<PathBuf>,
    /// Lean timeout in seconds.
    pub timeout_secs: u64,
    /// LLM endpoint proposing proof bodies.
    pub llm: LlmArgs,
    /// JSON output.
    pub json: bool,
}

/// Counts the candidates that reach the verifier, so the report can show
/// that a rejected response never did.
struct Counting<'a> {
    inner: &'a dyn LeanVerifier,
    calls: Cell<usize>,
}

impl LeanVerifier for Counting<'_> {
    fn verify(
        &self,
        source: &str,
        manifest: &StatementLockManifest,
    ) -> Result<ProofCertificate, LeanError> {
        self.calls.set(self.calls.get() + 1);
        self.inner.verify(source, manifest)
    }
}

#[derive(Debug, Serialize)]
struct RepairReport {
    composition_id: String,
    passed: bool,
    outcome: RepairOutcome,
    /// Sources handed to the verifier (the initial one included).
    verifier_calls: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    written: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trace_written: Option<PathBuf>,
    certificate: ProofCertificate,
    trace: RepairTrace,
}

/// `wireproof repair <composition> --out <file.lean> --base-url --model`
///
/// The statement lock is checked on the starting file and on every candidate
/// before the verifier sees it; a response that touches a statement or adds
/// `sorry` / `axiom` / interpolated strings aborts the loop (exit 1) without
/// running Lean. Exit 0 when the final source verifies, 1 when it does not,
/// 2 when the verifier or the endpoint could not be used at all.
pub fn repair(args: &RepairArgs, out: &mut dyn Write) -> Outcome {
    let comp: Composition = read_json(&args.composition)?;
    let emitted = emit_lean(&comp).map_err(|e| CliError::Usage(e.to_string()))?;
    let manifest = &emitted.manifest;
    let source = match &args.lean_file {
        Some(p) => read_text(p)?,
        None => emitted.source.clone(),
    };
    if let Err(v) = verify_statement_lock(manifest, &source) {
        if args.json {
            json_out(out, &v)?;
        } else {
            w(out, format!("REJECTED (Lean was not run): {v}"))?;
        }
        return Ok(false);
    }
    let client = args.llm.client()?;

    let mock;
    let subprocess;
    let inner: &dyn LeanVerifier = if args.mock_fail_then_pass {
        let first =
            manifest.theorems.keys().next().cloned().ok_or_else(|| {
                CliError::Usage("the composition has no theorem to repair".into())
            })?;
        mock = MockLeanVerifier::scripted(
            vec![MockOutcome::FailTheorem {
                theorem: first,
                message: "unsolved goals (mock)".into(),
            }],
            MockOutcome::Pass,
        );
        &mock
    } else {
        let resolved_lean = resolve_lean_bin(args.lean.as_deref());
        let mut v = match (&args.lake_project, &resolved_lean) {
            (Some(dir), _) => SubprocessLeanVerifier::lake(dir),
            (None, Some(bin)) => SubprocessLeanVerifier::with_command(vec![bin.clone()], None),
            (None, None) => SubprocessLeanVerifier::lean(),
        };
        v.timeout = Duration::from_secs(args.timeout_secs);
        subprocess = v;
        &subprocess
    };
    let verifier = Counting {
        inner,
        calls: Cell::new(0),
    };

    let initial = verifier
        .verify(&source, manifest)
        .map_err(|e| CliError::Usage(format!("initial verification: {e}")))?;
    let config = RepairConfig {
        max_attempts: args.max_attempts,
        ..RepairConfig::default()
    };
    let result = repair_proofs(&verifier, &client, &source, manifest, initial, &config)
        .map_err(|e| CliError::Usage(format!("repair: {e}")))?;
    let passed = result.passed();

    if let Some(p) = &args.trace_out {
        write_json(p, &result.trace)?;
    }
    if passed {
        write_atomic(&args.out, result.source.as_bytes())?;
    }
    let report = RepairReport {
        composition_id: comp.id.clone(),
        passed,
        outcome: result.trace.outcome.clone(),
        verifier_calls: verifier.calls.get(),
        written: passed.then(|| args.out.clone()),
        trace_written: args.trace_out.clone(),
        certificate: result.certificate,
        trace: result.trace,
    };
    if args.json {
        json_out(out, &report)?;
    } else {
        print_report(&report, out)?;
    }

    // An endpoint or toolchain that never worked is not a verdict on the proofs.
    let attempts = &report.trace.attempts;
    if let RepairOutcome::VerifierError { message } = &report.outcome {
        return Err(CliError::Usage(format!("verifier failed: {message}")));
    }
    if !passed
        && !attempts.is_empty()
        && attempts
            .iter()
            .all(|a| matches!(a.outcome, AttemptOutcome::LlmError { .. }))
    {
        return Err(CliError::Usage(
            "the LLM endpoint failed on every attempt (see the trace)".into(),
        ));
    }
    Ok(passed)
}

fn print_report(r: &RepairReport, out: &mut dyn Write) -> Result<(), CliError> {
    let outcome = match &r.outcome {
        RepairOutcome::AlreadyPassing => "ALREADY PASSING".to_string(),
        RepairOutcome::Repaired => "REPAIRED".to_string(),
        RepairOutcome::Exhausted => "EXHAUSTED".to_string(),
        RepairOutcome::AbortedOnTamper => {
            "ABORTED: a response broke the statement lock (Lean was not run on it)".to_string()
        }
        RepairOutcome::Unrepairable { reason } => format!("UNREPAIRABLE: {reason}"),
        RepairOutcome::VerifierError { message } => format!("VERIFIER ERROR: {message}"),
    };
    w(
        out,
        format!(
            "{outcome} `{}` after {} attempt(s), {} verifier call(s), lock sha256:{}",
            r.composition_id,
            r.trace.attempts.len(),
            r.verifier_calls,
            r.trace.statement_lock_digest
        ),
    )?;
    for a in &r.trace.attempts {
        let what = match &a.outcome {
            AttemptOutcome::LlmError { message } => format!("llm error: {message}"),
            AttemptOutcome::EmptyResponse => "empty response".into(),
            AttemptOutcome::Rejected { violations } => format!("rejected: {violations}"),
            AttemptOutcome::StillFailing { errors } => format!("still failing ({errors} error(s))"),
            AttemptOutcome::Verified => "verified".into(),
            AttemptOutcome::VerifierError { message } => format!("verifier error: {message}"),
        };
        w(out, format!("  attempt {}: {what}", a.attempt))?;
    }
    if let Some(p) = &r.written {
        w(out, format!("  wrote {}", p.display()))?;
    }
    if let Some(p) = &r.trace_written {
        w(out, format!("  trace {}", p.display()))?;
    }
    Ok(())
}
