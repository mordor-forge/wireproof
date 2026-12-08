//! Numeric check specifications.

use std::collections::BTreeSet;
use std::path::{Component, Path};

use serde::{Deserialize, Serialize};
use wireproof_core::canonical::{content_digest, is_sha256_hex};

/// Longest allowed timeout.
pub const MAX_TIMEOUT_SECS: u64 = 3600;
/// Largest allowed output cap.
pub const MAX_OUTPUT_BYTES: usize = 64 * 1024 * 1024;

fn default_timeout() -> u64 {
    60
}

fn default_max_output() -> usize {
    1024 * 1024
}

/// Pass criteria for one metric. All present criteria must hold.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetricExpectation {
    /// Metric name in the check's JSON output.
    pub metric: String,
    /// Reference value (needs `rel_tol` and/or `abs_tol`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected: Option<f64>,
    /// Relative tolerance: `|obs - exp| <= rel_tol * |exp|`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rel_tol: Option<f64>,
    /// Absolute tolerance: `|obs - exp| <= abs_tol`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub abs_tol: Option<f64>,
    /// Inclusive lower bound on the observed value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_bound: Option<f64>,
    /// Inclusive upper bound on the observed value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_bound: Option<f64>,
}

/// A sandboxed numeric check bound to one composition digest.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NumericCheckSpec {
    /// Check identifier.
    pub id: String,
    /// Content digest of the composition under test.
    pub composition_digest: String,
    /// argv; a relative program path containing `/` resolves inside the sandbox.
    pub command: Vec<String>,
    /// Hard wall-clock limit.
    #[serde(default = "default_timeout")]
    pub timeout_secs: u64,
    /// Cap on stdout and on stderr.
    #[serde(default = "default_max_output")]
    pub max_output_bytes: usize,
    /// Frozen pass criteria.
    pub expectations: Vec<MetricExpectation>,
    /// Files copied (relative to the spec's directory) into the sandbox.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stage_files: Vec<String>,
}

impl NumericCheckSpec {
    /// SHA-256 of the canonical JSON form; receipts bind to it.
    pub fn digest(&self) -> String {
        content_digest(self).expect("NumericCheckSpec serializes to JSON")
    }

    /// Every structural problem with the spec (empty when valid).
    pub fn problems(&self) -> Vec<String> {
        let mut p = Vec::new();
        if self.id.trim().is_empty() {
            p.push("`id` is empty".to_string());
        }
        if !is_sha256_hex(&self.composition_digest) {
            p.push("`composition_digest` must be 64 lowercase hex characters".into());
        }
        match self.command.first() {
            None => p.push("`command` is empty".into()),
            Some(prog) if prog.trim().is_empty() => p.push("`command[0]` is empty".into()),
            Some(_) => {}
        }
        if self.command.iter().any(|a| a.contains('\0')) {
            p.push("`command` contains a NUL byte".into());
        }
        if self.timeout_secs == 0 || self.timeout_secs > MAX_TIMEOUT_SECS {
            p.push(format!("`timeout_secs` must be in 1..={MAX_TIMEOUT_SECS}"));
        }
        if self.max_output_bytes == 0 || self.max_output_bytes > MAX_OUTPUT_BYTES {
            p.push(format!(
                "`max_output_bytes` must be in 1..={MAX_OUTPUT_BYTES}"
            ));
        }
        if self.expectations.is_empty() {
            p.push("no `expectations`: a check must assert something".into());
        }
        let mut seen = BTreeSet::new();
        for e in &self.expectations {
            p.extend(expectation_problems(e));
            if !seen.insert(e.metric.as_str()) {
                p.push(format!("metric `{}` has two expectations", e.metric));
            }
        }
        let mut staged = BTreeSet::new();
        for f in &self.stage_files {
            if let Err(e) = check_relative(f) {
                p.push(format!("stage file `{f}`: {e}"));
            }
            if !staged.insert(f.as_str()) {
                p.push(format!("stage file `{f}` listed twice"));
            }
        }
        p
    }
}

fn expectation_problems(e: &MetricExpectation) -> Vec<String> {
    let mut p = Vec::new();
    let name = &e.metric;
    if name.trim().is_empty() {
        p.push("an expectation has an empty `metric`".into());
    }
    let fields = [
        ("expected", e.expected),
        ("rel_tol", e.rel_tol),
        ("abs_tol", e.abs_tol),
        ("min_bound", e.min_bound),
        ("max_bound", e.max_bound),
    ];
    for (field, value) in fields {
        if value.is_some_and(|v| !v.is_finite()) {
            p.push(format!("`{name}.{field}` must be finite"));
        }
    }
    for (field, value) in [("rel_tol", e.rel_tol), ("abs_tol", e.abs_tol)] {
        if value.is_some_and(|v| v < 0.0) {
            p.push(format!("`{name}.{field}` must be non-negative"));
        }
    }
    let has_tol = e.rel_tol.is_some() || e.abs_tol.is_some();
    if e.expected.is_some() && !has_tol {
        p.push(format!(
            "`{name}` has `expected` but no `rel_tol`/`abs_tol`"
        ));
    }
    if e.expected.is_none() && has_tol {
        p.push(format!("`{name}` has a tolerance but no `expected`"));
    }
    if e.expected.is_none() && e.min_bound.is_none() && e.max_bound.is_none() {
        p.push(format!("`{name}` asserts nothing"));
    }
    if let (Some(lo), Some(hi)) = (e.min_bound, e.max_bound) {
        if lo > hi {
            p.push(format!("`{name}`: min_bound {lo} > max_bound {hi}"));
        }
    }
    p
}

/// Accepts only plain relative paths (no root, no `..`, no `.`-only).
pub fn check_relative(path: &str) -> Result<(), String> {
    if path.is_empty() || path.contains('\0') {
        return Err("empty or contains NUL".into());
    }
    let p = Path::new(path);
    let mut normal = 0;
    for c in p.components() {
        match c {
            Component::Normal(_) => normal += 1,
            Component::CurDir => {}
            Component::ParentDir => return Err("must not contain `..`".into()),
            Component::RootDir | Component::Prefix(_) => {
                return Err("must be relative".into());
            }
        }
    }
    if normal == 0 {
        return Err("names no file".into());
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn spec(command: &[&str], expectations: Vec<MetricExpectation>) -> NumericCheckSpec {
        NumericCheckSpec {
            id: "check".into(),
            composition_digest: "a".repeat(64),
            command: command.iter().map(|s| s.to_string()).collect(),
            timeout_secs: 10,
            max_output_bytes: 64 * 1024,
            expectations,
            stage_files: Vec::new(),
        }
    }

    pub(crate) fn near(metric: &str, expected: f64, rel_tol: f64) -> MetricExpectation {
        MetricExpectation {
            metric: metric.into(),
            expected: Some(expected),
            rel_tol: Some(rel_tol),
            abs_tol: None,
            min_bound: None,
            max_bound: None,
        }
    }

    #[test]
    fn valid_spec_has_no_problems_and_a_stable_digest() {
        let s = spec(&["python3", "check.py"], vec![near("ratio", 1.0, 0.01)]);
        assert!(s.problems().is_empty(), "{:?}", s.problems());
        assert_eq!(s.digest(), s.clone().digest());
        let mut t = s.clone();
        t.expectations[0].rel_tol = Some(0.5);
        assert_ne!(
            s.digest(),
            t.digest(),
            "loosening a tolerance must change the digest"
        );
    }

    #[test]
    fn invalid_specs_are_rejected() {
        let mut s = spec(&[], vec![]);
        s.composition_digest = "nope".into();
        s.timeout_secs = 0;
        let p = s.problems().join("\n");
        for needle in [
            "composition_digest",
            "`command` is empty",
            "timeout_secs",
            "expectations",
        ] {
            assert!(p.contains(needle), "missing {needle}: {p}");
        }
        let bad = MetricExpectation {
            metric: "m".into(),
            expected: Some(f64::NAN),
            rel_tol: Some(-1.0),
            abs_tol: None,
            min_bound: Some(2.0),
            max_bound: Some(1.0),
        };
        let p = expectation_problems(&bad).join("\n");
        assert!(p.contains("finite") && p.contains("non-negative") && p.contains("min_bound"));
        let nothing = MetricExpectation {
            metric: "m".into(),
            expected: None,
            rel_tol: None,
            abs_tol: None,
            min_bound: None,
            max_bound: None,
        };
        assert!(expectation_problems(&nothing)[0].contains("asserts nothing"));
        let mut dup = spec(&["x"], vec![near("m", 1.0, 0.1), near("m", 2.0, 0.1)]);
        dup.stage_files = vec![
            "../secret".into(),
            "/etc/passwd".into(),
            "a.py".into(),
            "a.py".into(),
        ];
        let p = dup.problems().join("\n");
        assert!(p.contains("two expectations"));
        assert!(p.contains("`..`") && p.contains("must be relative") && p.contains("twice"));
    }

    #[test]
    fn unknown_fields_are_rejected() {
        let json =
            r#"{"id":"c","composition_digest":"x","command":["a"],"expectations":[],"relax":true}"#;
        assert!(serde_json::from_str::<NumericCheckSpec>(json).is_err());
    }
}
