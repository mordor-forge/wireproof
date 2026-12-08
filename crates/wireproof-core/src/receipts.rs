//! Immutable verification artifacts: Lean proof certificates and numeric check
//! receipts. They live in the core crate so the registry can store them without
//! depending on the crates that produce them.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::canonical;

/// Severity of a Lean compiler message.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DiagnosticSeverity {
    /// Compilation error.
    Error,
    /// Warning (e.g. `declaration uses 'sorry'`).
    Warning,
    /// Informational output.
    Info,
}

/// A parsed `file:line:col: severity: message` diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDiagnostic {
    /// Severity.
    pub severity: DiagnosticSeverity,
    /// File name as reported by Lean.
    pub file: String,
    /// 1-based line.
    pub line: u32,
    /// 0-based column (Lean convention).
    pub column: u32,
    /// Message text (may span several lines).
    pub message: String,
}

/// Result of running a Lean verifier on a statement-locked source.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProofCertificate {
    /// Composition id.
    pub composition_id: String,
    /// Content digest of the verified composition.
    pub composition_digest: String,
    /// Content digest of the statement-lock manifest the source was checked against.
    pub statement_lock_digest: String,
    /// SHA-256 of the exact Lean source that was compiled.
    pub source_digest: String,
    /// Locked theorem names (fully qualified).
    pub theorems: Vec<String>,
    /// `lean --version` output (or the mock's identity).
    pub lean_version: String,
    /// Verifier implementation (`subprocess`, `mock`).
    pub verifier: String,
    /// Whether every locked theorem compiled with no errors and only standard axioms.
    pub passed: bool,
    /// Compiler diagnostics.
    pub diagnostics: Vec<LeanDiagnostic>,
    /// Axioms each theorem depends on (from `#print axioms`).
    pub axioms: BTreeMap<String, Vec<String>>,
    /// Wall-clock duration of the verification.
    pub elapsed_ms: u64,
    /// When the verification finished (RFC 3339, UTC).
    pub verified_at_utc: String,
}

impl ProofCertificate {
    /// SHA-256 of the canonical JSON form.
    pub fn content_digest(&self) -> String {
        canonical::content_digest(self).expect("ProofCertificate serializes to JSON")
    }

    /// Error diagnostics only.
    pub fn errors(&self) -> impl Iterator<Item = &LeanDiagnostic> {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == DiagnosticSeverity::Error)
    }
}

/// Grading outcome of one metric expectation.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MetricResult {
    /// Metric name.
    pub metric: String,
    /// Observed value, when present and finite.
    pub observed: Option<f64>,
    /// Observed value as text (`NaN`, `Infinity`, `missing`, ...).
    pub observed_raw: String,
    /// Expected value, if the expectation had one.
    pub expected: Option<f64>,
    /// `|observed - expected|`.
    pub abs_error: Option<f64>,
    /// `|observed - expected| / |expected|` (absent when expected is 0).
    pub rel_error: Option<f64>,
    /// Relative tolerance applied.
    pub rel_tol: Option<f64>,
    /// Absolute tolerance applied.
    pub abs_tol: Option<f64>,
    /// Inclusive lower bound applied.
    pub min_bound: Option<f64>,
    /// Inclusive upper bound applied.
    pub max_bound: Option<f64>,
    /// Whether the metric passed.
    pub passed: bool,
    /// Explanation of the verdict.
    pub reason: String,
}

/// Content-addressed record of one sandboxed numeric check.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NumericCheckReceipt {
    /// Check id from the spec.
    pub check_id: String,
    /// Content digest of the (frozen) check spec.
    pub spec_digest: String,
    /// Composition the check targets.
    pub composition_digest: String,
    /// Executed argv.
    pub command: Vec<String>,
    /// SHA-256 of every staged input file, by sandbox file name.
    pub staged_inputs: BTreeMap<String, String>,
    /// Process exit code (absent when killed by a signal).
    pub exit_code: Option<i32>,
    /// Whether the hard timeout fired.
    pub timed_out: bool,
    /// Whether stdout or stderr exceeded the output cap.
    pub output_truncated: bool,
    /// SHA-256 of the captured stdout.
    pub stdout_digest: String,
    /// Overall verdict.
    pub passed: bool,
    /// Why the check failed before (or instead of) metric grading.
    pub failure: Option<String>,
    /// Per-metric grading table.
    pub metrics: Vec<MetricResult>,
    /// Wall-clock duration.
    pub elapsed_ms: u64,
    /// When the check finished (RFC 3339, UTC).
    pub executed_at_utc: String,
}

impl NumericCheckReceipt {
    /// SHA-256 of the canonical JSON form.
    pub fn content_digest(&self) -> String {
        canonical::content_digest(self).expect("NumericCheckReceipt serializes to JSON")
    }
}
