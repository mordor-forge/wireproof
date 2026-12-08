//! The frozen grader: parses a check's `{"metrics": {...}}` output and
//! applies the spec's expectations in deterministic Rust. Nothing the check
//! prints can change a criterion; non-finite and missing values always fail.

use std::collections::BTreeMap;

use serde_json::Value;
use wireproof_core::receipts::MetricResult;

use crate::spec::MetricExpectation;

/// One reported metric value.
#[derive(Debug, Clone, PartialEq)]
pub enum ObservedValue {
    /// A finite number.
    Finite(f64),
    /// `NaN`, `Infinity` or `-Infinity`.
    NonFinite(String),
    /// Anything else (string, bool, null, object, …), as JSON text.
    Invalid(String),
}

impl ObservedValue {
    fn raw(&self) -> String {
        match self {
            Self::Finite(v) if *v != 0.0 && (v.abs() < 1e-4 || v.abs() >= 1e16) => {
                format!("{v:e}")
            }
            Self::Finite(v) => format!("{v}"),
            Self::NonFinite(s) | Self::Invalid(s) => s.clone(),
        }
    }
}

const NON_FINITE: [&str; 3] = ["-Infinity", "Infinity", "NaN"];

/// Quotes bare `NaN` / `Infinity` / `-Infinity` tokens outside JSON strings
/// (Python's `json.dumps` emits them) so the document parses.
fn quote_non_finite(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut in_str = false;
    let mut escaped = false;
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if in_str {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_str = false;
            }
            rest = &rest[c.len_utf8()..];
            continue;
        }
        if c == '"' {
            in_str = true;
            out.push(c);
            rest = &rest[1..];
            continue;
        }
        if let Some(tok) = NON_FINITE.iter().find(|t| rest.starts_with(**t)) {
            let boundary = rest[tok.len()..]
                .chars()
                .next()
                .is_none_or(|n| !n.is_alphanumeric() && n != '_');
            if boundary {
                out.push('"');
                out.push_str(tok);
                out.push('"');
                rest = &rest[tok.len()..];
                continue;
            }
        }
        out.push(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

fn metrics_object(text: &str) -> Option<BTreeMap<String, ObservedValue>> {
    let v: Value = serde_json::from_str(&quote_non_finite(text)).ok()?;
    let metrics = v.as_object()?.get("metrics")?.as_object()?;
    Some(
        metrics
            .iter()
            .map(|(k, v)| {
                let obs = match v {
                    Value::Number(n) => match n.as_f64() {
                        Some(f) if f.is_finite() => ObservedValue::Finite(f),
                        _ => ObservedValue::NonFinite(n.to_string()),
                    },
                    Value::String(s) if NON_FINITE.contains(&s.as_str()) => {
                        ObservedValue::NonFinite(s.clone())
                    }
                    other => ObservedValue::Invalid(other.to_string()),
                };
                (k.clone(), obs)
            })
            .collect(),
    )
}

/// Finds the metrics document: the whole stdout, or else the last line that
/// is a JSON object with a `metrics` object.
pub fn parse_metrics(stdout: &str) -> Result<BTreeMap<String, ObservedValue>, String> {
    if let Some(m) = metrics_object(stdout.trim()) {
        return Ok(m);
    }
    stdout
        .lines()
        .rev()
        .map(str::trim)
        .filter(|l| l.starts_with('{'))
        .find_map(metrics_object)
        .ok_or_else(|| "stdout contains no JSON object with a `metrics` object".to_string())
}

/// `a <= b`, false whenever either side is NaN.
fn le(a: f64, b: f64) -> bool {
    matches!(
        a.partial_cmp(&b),
        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Equal)
    )
}

/// Grades one expectation.
pub fn grade_metric(exp: &MetricExpectation, observed: Option<&ObservedValue>) -> MetricResult {
    let mut r = MetricResult {
        metric: exp.metric.clone(),
        observed: None,
        observed_raw: observed.map_or_else(|| "missing".into(), ObservedValue::raw),
        expected: exp.expected,
        abs_error: None,
        rel_error: None,
        rel_tol: exp.rel_tol,
        abs_tol: exp.abs_tol,
        min_bound: exp.min_bound,
        max_bound: exp.max_bound,
        passed: false,
        reason: String::new(),
    };
    let obs = match observed {
        None => {
            r.reason = "metric missing from output".into();
            return r;
        }
        Some(ObservedValue::NonFinite(s)) => {
            r.reason = format!("non-finite value `{s}`");
            return r;
        }
        Some(ObservedValue::Invalid(s)) => {
            r.reason = format!("not a number: {s}");
            return r;
        }
        Some(ObservedValue::Finite(v)) => *v,
    };
    r.observed = Some(obs);
    let mut failures = Vec::new();
    if let Some(expected) = exp.expected {
        let abs = (obs - expected).abs();
        r.abs_error = Some(abs);
        r.rel_error = (expected != 0.0).then(|| abs / expected.abs());
        let allowed = exp
            .abs_tol
            .unwrap_or(0.0)
            .max(exp.rel_tol.unwrap_or(0.0) * expected.abs());
        if !allowed.is_finite() {
            // `rel_tol * |expected|` overflowed: an infinite tolerance would
            // accept any value, so the check fails closed.
            failures.push(format!(
                "tolerance overflows: rel_tol {} * |{expected}| is not finite",
                exp.rel_tol.unwrap_or(0.0)
            ));
        } else if !le(abs, allowed) {
            failures.push(format!(
                "|{obs} - {expected}| = {abs:e} exceeds tolerance {allowed:e}"
            ));
        }
    }
    if let Some(lo) = exp.min_bound {
        if !le(lo, obs) {
            failures.push(format!("{obs} < min_bound {lo}"));
        }
    }
    if let Some(hi) = exp.max_bound {
        if !le(obs, hi) {
            failures.push(format!("{obs} > max_bound {hi}"));
        }
    }
    r.passed = failures.is_empty();
    r.reason = if r.passed {
        "within tolerance".into()
    } else {
        failures.join("; ")
    };
    r
}

/// Grades every expectation (in spec order) against parsed metrics.
pub fn grade(
    expectations: &[MetricExpectation],
    metrics: &BTreeMap<String, ObservedValue>,
) -> Vec<MetricResult> {
    expectations
        .iter()
        .map(|e| grade_metric(e, metrics.get(&e.metric)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spec::tests::near;

    #[test]
    fn parses_python_style_non_finite_values() {
        let m = parse_metrics(
            "progress...\n{\"metrics\": {\"a\": NaN, \"b\": -Infinity, \"c\": 1.5, \"d\": \"NaN\", \"e\": \"x NaN\", \"f\": null}}\n",
        )
        .unwrap();
        assert_eq!(m["a"], ObservedValue::NonFinite("NaN".into()));
        assert_eq!(m["b"], ObservedValue::NonFinite("-Infinity".into()));
        assert_eq!(m["c"], ObservedValue::Finite(1.5));
        assert_eq!(m["d"], ObservedValue::NonFinite("NaN".into()));
        assert_eq!(m["e"], ObservedValue::Invalid("\"x NaN\"".into()));
        assert_eq!(m["f"], ObservedValue::Invalid("null".into()));
        assert!(parse_metrics("no json here").is_err());
        assert!(parse_metrics("{\"metric\": {}}").is_err());
        assert!(parse_metrics("{\"metrics\": [1]}").is_err());
        // NaNs inside identifiers are untouched.
        assert!(parse_metrics("{\"metrics\": {\"x\": NaNa}}").is_err());
    }

    #[test]
    fn tolerance_and_bounds() {
        let e = near("r", 2.0, 0.01);
        assert!(grade_metric(&e, Some(&ObservedValue::Finite(2.019))).passed);
        let r = grade_metric(&e, Some(&ObservedValue::Finite(2.03)));
        assert!(!r.passed);
        assert!((r.rel_error.unwrap() - 0.015).abs() < 1e-12);
        assert!(r.reason.contains("exceeds tolerance"));

        let both = MetricExpectation {
            abs_tol: Some(0.1),
            ..near("r", 0.0, 0.01)
        };
        let r = grade_metric(&both, Some(&ObservedValue::Finite(0.05)));
        assert!(r.passed && r.rel_error.is_none());

        let bounded = MetricExpectation {
            metric: "b".into(),
            expected: None,
            rel_tol: None,
            abs_tol: None,
            min_bound: Some(1.0),
            max_bound: Some(1.0),
        };
        assert!(grade_metric(&bounded, Some(&ObservedValue::Finite(1.0))).passed);
        assert!(!grade_metric(&bounded, Some(&ObservedValue::Finite(1.0 + 1e-12))).passed);
    }

    #[test]
    fn overflowing_tolerances_fail_closed() {
        // rel_tol * |expected| overflows to +inf: no finite error may pass.
        let e = near("r", 1e308, 10.0);
        for obs in [0.0, -1e308, 1e308] {
            let r = grade_metric(&e, Some(&ObservedValue::Finite(obs)));
            assert!(!r.passed, "{obs} passed: {}", r.reason);
            assert!(r.reason.contains("tolerance overflows"), "{}", r.reason);
        }
        // Large but finite tolerances still work.
        let e = near("r", 1e300, 0.5);
        assert!(grade_metric(&e, Some(&ObservedValue::Finite(1.2e300))).passed);
    }

    #[test]
    fn nan_inf_missing_and_garbage_always_fail() {
        let wide = MetricExpectation {
            metric: "r".into(),
            expected: Some(1.0),
            rel_tol: Some(1e300),
            abs_tol: Some(f64::MAX),
            min_bound: None,
            max_bound: None,
        };
        for obs in [
            None,
            Some(ObservedValue::NonFinite("NaN".into())),
            Some(ObservedValue::NonFinite("Infinity".into())),
            Some(ObservedValue::Invalid("\"1.0\"".into())),
        ] {
            let r = grade_metric(&wide, obs.as_ref());
            assert!(!r.passed, "{obs:?} passed");
            assert!(r.observed.is_none());
        }
        let results = grade(&[near("missing", 1.0, 0.1)], &BTreeMap::new());
        assert_eq!(results[0].observed_raw, "missing");
    }
}
