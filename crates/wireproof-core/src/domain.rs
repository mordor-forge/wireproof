//! Admissible numeric / logical domains and exact compatibility classification.
//!
//! [`classify`] answers: "if a value produced inside `src` is wired into a
//! port that only admits `dst`, what is guaranteed?" Interval reasoning is
//! exact on IEEE-754 values: open and closed endpoints are tracked separately
//! and NaN / infinite bounds are rejected up front.

use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Errors for malformed domains.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum DomainError {
    /// A bound is NaN.
    #[error("domain bound is NaN")]
    NanBound,
    /// A bound is ±∞ (use `None` for an unbounded side).
    #[error("domain bound is infinite; omit the bound instead")]
    InfiniteBound,
    /// `min > max`.
    #[error("inverted interval: min {min} > max {max}")]
    Inverted {
        /// Lower bound.
        min: f64,
        /// Upper bound.
        max: f64,
    },
    /// `min == max` with an open endpoint: the interval is empty.
    #[error("empty interval at {value}: a degenerate interval must be closed on both sides")]
    EmptyInterval {
        /// The coinciding bound.
        value: f64,
    },
    /// A discrete set has no members.
    #[error("discrete set is empty")]
    EmptySet,
    /// A discrete set lists the same member twice.
    #[error("discrete set contains duplicate value `{0}`")]
    DuplicateSetValue(String),
    /// A predicate domain has an empty name.
    #[error("predicate domain has an empty name")]
    EmptyPredicate,
}

/// An admissible domain for a port or assumption.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum DomainBound {
    /// Any real number.
    Real,
    /// `x > 0`.
    Positive,
    /// `x >= 0`.
    NonNegative,
    /// A (possibly half-open or unbounded) interval.
    Interval {
        /// Lower bound; `None` is unbounded below.
        #[serde(default)]
        min: Option<f64>,
        /// Upper bound; `None` is unbounded above.
        #[serde(default)]
        max: Option<f64>,
        /// Whether `min` itself is admissible.
        #[serde(default = "default_true")]
        min_inclusive: bool,
        /// Whether `max` itself is admissible.
        #[serde(default = "default_true")]
        max_inclusive: bool,
    },
    /// A finite set of admissible values (numeric strings are compared as numbers).
    DiscreteSet(Vec<String>),
    /// A named symbolic constraint that cannot be decided numerically.
    Predicate(String),
}

fn default_true() -> bool {
    true
}

/// Result of classifying `src` (producer) against `dst` (consumer).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DomainCompat {
    /// Every value of `src` is admissible in `dst`.
    GuaranteedSubset,
    /// Some but not all values of `src` are admissible; a runtime guard is required.
    PartialOverlap {
        /// Guard expression (over `x`) that must hold before the value is consumed.
        guard_required: String,
    },
    /// No value of `src` is admissible in `dst`.
    Disjoint,
    /// Both sides carry the same named predicate.
    SymbolicMatch,
    /// Symbolic predicates that cannot be compared numerically.
    SymbolicUnknown,
}

impl DomainCompat {
    /// Short machine label (`guaranteed_subset`, `partial_overlap`, ...).
    pub fn label(&self) -> &'static str {
        match self {
            Self::GuaranteedSubset => "guaranteed_subset",
            Self::PartialOverlap { .. } => "partial_overlap",
            Self::Disjoint => "disjoint",
            Self::SymbolicMatch => "symbolic_match",
            Self::SymbolicUnknown => "symbolic_unknown",
        }
    }
}

/// One endpoint of a real interval. Unbounded sides use ±∞ with `inclusive = false`.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Endpoint {
    /// Endpoint value (finite, or ±∞ for unbounded).
    pub value: f64,
    /// Whether the endpoint belongs to the interval.
    pub inclusive: bool,
}

/// A non-empty real interval with exact open/closed endpoints.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RealInterval {
    /// Lower endpoint.
    pub lo: Endpoint,
    /// Upper endpoint.
    pub hi: Endpoint,
}

impl RealInterval {
    const UNBOUNDED_LO: Endpoint = Endpoint {
        value: f64::NEG_INFINITY,
        inclusive: false,
    };
    const UNBOUNDED_HI: Endpoint = Endpoint {
        value: f64::INFINITY,
        inclusive: false,
    };

    /// The whole real line.
    pub const fn real() -> Self {
        Self {
            lo: Self::UNBOUNDED_LO,
            hi: Self::UNBOUNDED_HI,
        }
    }

    /// The closed degenerate interval `[v, v]`.
    pub fn point(v: f64) -> Self {
        let e = Endpoint {
            value: v,
            inclusive: true,
        };
        Self { lo: e, hi: e }
    }

    /// Whether `x` lies in the interval.
    pub fn contains(&self, x: f64) -> bool {
        if x.is_nan() {
            return false;
        }
        let lo_ok = x > self.lo.value || (x == self.lo.value && self.lo.inclusive);
        let hi_ok = x < self.hi.value || (x == self.hi.value && self.hi.inclusive);
        lo_ok && hi_ok
    }

    /// Exact subset test `self ⊆ other`.
    pub fn is_subset_of(&self, other: &RealInterval) -> bool {
        let lo_ok = self.lo.value > other.lo.value
            || (self.lo.value == other.lo.value && (other.lo.inclusive || !self.lo.inclusive));
        let hi_ok = self.hi.value < other.hi.value
            || (self.hi.value == other.hi.value && (other.hi.inclusive || !self.hi.inclusive));
        lo_ok && hi_ok
    }

    /// Exact intersection, or `None` when empty.
    pub fn intersect(&self, other: &RealInterval) -> Option<RealInterval> {
        let lo = if self.lo.value > other.lo.value {
            self.lo
        } else if self.lo.value < other.lo.value {
            other.lo
        } else {
            Endpoint {
                value: self.lo.value,
                inclusive: self.lo.inclusive && other.lo.inclusive,
            }
        };
        let hi = if self.hi.value < other.hi.value {
            self.hi
        } else if self.hi.value > other.hi.value {
            other.hi
        } else {
            Endpoint {
                value: self.hi.value,
                inclusive: self.hi.inclusive && other.hi.inclusive,
            }
        };
        let empty =
            lo.value > hi.value || (lo.value == hi.value && !(lo.inclusive && hi.inclusive));
        (!empty).then_some(RealInterval { lo, hi })
    }

    /// Image of the interval under `x ↦ s·x` (`s` finite).
    pub fn scaled(&self, s: f64) -> RealInterval {
        fn mul(e: Endpoint, s: f64) -> Endpoint {
            let v = e.value * s;
            Endpoint {
                value: v,
                // A finite endpoint pushed to ±∞ by overflow is no longer attained.
                inclusive: e.inclusive && v.is_finite(),
            }
        }
        if s == 0.0 {
            return RealInterval::point(0.0);
        }
        if s > 0.0 {
            RealInterval {
                lo: mul(self.lo, s),
                hi: mul(self.hi, s),
            }
        } else {
            RealInterval {
                lo: mul(self.hi, s),
                hi: mul(self.lo, s),
            }
        }
    }
}

/// A domain viewed as a decidable numeric or categorical set.
#[derive(Debug, Clone, PartialEq)]
enum Shape {
    Interval(RealInterval),
    Points(Vec<f64>),
    Labels(BTreeSet<String>),
    Symbol(String),
}

fn check_bound(v: f64) -> Result<(), DomainError> {
    if v.is_nan() {
        Err(DomainError::NanBound)
    } else if v.is_infinite() {
        Err(DomainError::InfiniteBound)
    } else {
        Ok(())
    }
}

/// Formats a finite f64 deterministically without exponent notation.
pub fn fmt_number(v: f64) -> String {
    if v == 0.0 {
        // Collapse -0.0.
        return "0".to_string();
    }
    format!("{v}")
}

impl DomainBound {
    /// Closed interval `[min, max]`.
    pub fn closed(min: f64, max: f64) -> Self {
        Self::Interval {
            min: Some(min),
            max: Some(max),
            min_inclusive: true,
            max_inclusive: true,
        }
    }

    /// General interval constructor.
    pub fn interval(
        min: Option<f64>,
        max: Option<f64>,
        min_inclusive: bool,
        max_inclusive: bool,
    ) -> Self {
        Self::Interval {
            min,
            max,
            min_inclusive,
            max_inclusive,
        }
    }

    /// Rejects NaN / infinite bounds, inverted or empty intervals, empty or
    /// duplicated sets and unnamed predicates.
    pub fn validate(&self) -> Result<(), DomainError> {
        match self {
            Self::Real | Self::Positive | Self::NonNegative => Ok(()),
            Self::Interval {
                min,
                max,
                min_inclusive,
                max_inclusive,
            } => {
                if let Some(v) = min {
                    check_bound(*v)?;
                }
                if let Some(v) = max {
                    check_bound(*v)?;
                }
                if let (Some(lo), Some(hi)) = (min, max) {
                    if lo > hi {
                        return Err(DomainError::Inverted { min: *lo, max: *hi });
                    }
                    if lo == hi && !(*min_inclusive && *max_inclusive) {
                        return Err(DomainError::EmptyInterval { value: *lo });
                    }
                }
                Ok(())
            }
            Self::DiscreteSet(values) => {
                if values.is_empty() {
                    return Err(DomainError::EmptySet);
                }
                let mut seen = BTreeSet::new();
                for v in values {
                    if let Ok(x) = v.trim().parse::<f64>() {
                        check_bound(x)?;
                    }
                    if !seen.insert(v.as_str()) {
                        return Err(DomainError::DuplicateSetValue(v.clone()));
                    }
                }
                Ok(())
            }
            Self::Predicate(name) => {
                if name.trim().is_empty() {
                    Err(DomainError::EmptyPredicate)
                } else {
                    Ok(())
                }
            }
        }
    }

    /// The domain as a real interval, when it is one.
    pub fn as_interval(&self) -> Option<RealInterval> {
        match self {
            Self::Real => Some(RealInterval::real()),
            Self::Positive => Some(RealInterval {
                lo: Endpoint {
                    value: 0.0,
                    inclusive: false,
                },
                hi: RealInterval::UNBOUNDED_HI,
            }),
            Self::NonNegative => Some(RealInterval {
                lo: Endpoint {
                    value: 0.0,
                    inclusive: true,
                },
                hi: RealInterval::UNBOUNDED_HI,
            }),
            Self::Interval {
                min,
                max,
                min_inclusive,
                max_inclusive,
            } => Some(RealInterval {
                lo: min.map_or(RealInterval::UNBOUNDED_LO, |v| Endpoint {
                    value: v,
                    inclusive: *min_inclusive,
                }),
                hi: max.map_or(RealInterval::UNBOUNDED_HI, |v| Endpoint {
                    value: v,
                    inclusive: *max_inclusive,
                }),
            }),
            Self::DiscreteSet(_) | Self::Predicate(_) => None,
        }
    }

    fn numeric_points(values: &[String]) -> Option<Vec<f64>> {
        values
            .iter()
            .map(|v| v.trim().parse::<f64>().ok().filter(|x| x.is_finite()))
            .collect()
    }

    fn shape(&self) -> Shape {
        match self {
            Self::DiscreteSet(values) => match Self::numeric_points(values) {
                Some(points) => Shape::Points(points),
                None => Shape::Labels(values.iter().cloned().collect()),
            },
            Self::Predicate(name) => Shape::Symbol(name.clone()),
            other => Shape::Interval(other.as_interval().unwrap_or(RealInterval::real())),
        }
    }

    /// Whether a concrete numeric value is admissible (predicates are never decided).
    pub fn contains(&self, x: f64) -> bool {
        match self.shape() {
            Shape::Interval(iv) => iv.contains(x),
            Shape::Points(points) => x.is_finite() && points.contains(&x),
            Shape::Labels(_) | Shape::Symbol(_) => false,
        }
    }

    /// Image of the domain under multiplication by a finite non-zero wire scale.
    pub fn scaled(&self, s: f64) -> DomainBound {
        if s == 1.0 {
            return self.clone();
        }
        match self.shape() {
            Shape::Interval(iv) => {
                let r = iv.scaled(s);
                // `-∞` below / `+∞` above means unbounded. A lower endpoint at
                // `+∞` (upper at `-∞`) can only come from a finite endpoint
                // overflowing: the image lies beyond f64::MAX, so keep it as an
                // open bound there rather than dropping it, which would widen
                // the domain to the whole real line.
                let min = match r.lo.value {
                    v if v == f64::NEG_INFINITY => None,
                    v if v == f64::INFINITY => Some(f64::MAX),
                    v => Some(v),
                };
                let max = match r.hi.value {
                    v if v == f64::INFINITY => None,
                    v if v == f64::NEG_INFINITY => Some(-f64::MAX),
                    v => Some(v),
                };
                DomainBound::Interval {
                    min,
                    max,
                    min_inclusive: r.lo.inclusive,
                    max_inclusive: r.hi.inclusive,
                }
            }
            Shape::Points(points) => {
                DomainBound::DiscreteSet(points.iter().map(|p| fmt_number(p * s)).collect())
            }
            Shape::Labels(_) | Shape::Symbol(_) => self.clone(),
        }
    }

    /// Human-readable guard over variable `var` that enforces this domain.
    pub fn guard_expr(&self, var: &str) -> String {
        match self {
            Self::Real => "true".to_string(),
            Self::Positive => format!("{var} > 0"),
            Self::NonNegative => format!("{var} >= 0"),
            Self::Interval {
                min,
                max,
                min_inclusive,
                max_inclusive,
            } => {
                let lo_op = if *min_inclusive { "<=" } else { "<" };
                let hi_op = if *max_inclusive { "<=" } else { "<" };
                match (min, max) {
                    (Some(lo), Some(hi)) => {
                        format!(
                            "{} {lo_op} {var} {hi_op} {}",
                            fmt_number(*lo),
                            fmt_number(*hi)
                        )
                    }
                    (Some(lo), None) => format!("{var} {} {}", flip(lo_op), fmt_number(*lo)),
                    (None, Some(hi)) => format!("{var} {hi_op} {}", fmt_number(*hi)),
                    (None, None) => "true".to_string(),
                }
            }
            Self::DiscreteSet(values) => format!("{var} in {{{}}}", values.join(", ")),
            Self::Predicate(name) => format!("{name}({var})"),
        }
    }

    /// Lean 4 proposition over `var` (of type `Rat`) for numeric domains.
    /// Returns `None` for categorical sets and named predicates.
    pub fn lean_predicate(&self, var: &str) -> Option<String> {
        match self.shape() {
            Shape::Interval(iv) => {
                let mut parts = Vec::new();
                if iv.lo.value.is_finite() {
                    let op = if iv.lo.inclusive { "≤" } else { "<" };
                    parts.push(format!("{} {op} {var}", lean_literal(iv.lo.value)));
                }
                if iv.hi.value.is_finite() {
                    let op = if iv.hi.inclusive { "≤" } else { "<" };
                    parts.push(format!("{var} {op} {}", lean_literal(iv.hi.value)));
                }
                Some(if parts.is_empty() {
                    "True".to_string()
                } else {
                    parts.join(" ∧ ")
                })
            }
            Shape::Points(points) => Some(
                points
                    .iter()
                    .map(|p| format!("{var} = {}", lean_literal(*p)))
                    .collect::<Vec<_>>()
                    .join(" ∨ "),
            ),
            Shape::Labels(_) | Shape::Symbol(_) => None,
        }
    }
}

/// Exact Lean 4 literal for a finite decimal value (scientific literals are
/// exact rationals for `Rat`).
pub fn lean_literal(v: f64) -> String {
    let s = fmt_number(v);
    if let Some(rest) = s.strip_prefix('-') {
        format!("(-{rest})")
    } else {
        s
    }
}

fn flip(op: &str) -> &'static str {
    if op == "<=" { ">=" } else { ">" }
}

impl fmt::Display for DomainBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Real => f.write_str("ℝ"),
            Self::Positive => f.write_str("(0, ∞)"),
            Self::NonNegative => f.write_str("[0, ∞)"),
            Self::Interval {
                min,
                max,
                min_inclusive,
                max_inclusive,
            } => {
                let lb = if min.is_some() && *min_inclusive {
                    '['
                } else {
                    '('
                };
                let rb = if max.is_some() && *max_inclusive {
                    ']'
                } else {
                    ')'
                };
                let lo = min.map_or("-∞".to_string(), fmt_number);
                let hi = max.map_or("∞".to_string(), fmt_number);
                write!(f, "{lb}{lo}, {hi}{rb}")
            }
            Self::DiscreteSet(values) => write!(f, "{{{}}}", values.join(", ")),
            Self::Predicate(name) => write!(f, "⟨{name}⟩"),
        }
    }
}

fn label_key(s: &str) -> String {
    s.trim().to_string()
}

/// Classifies wiring a producer domain `src` into a consumer domain `dst`.
///
/// Guarantees (for valid domains):
/// * reflexivity: `classify(d, d)` is `GuaranteedSubset` or `SymbolicMatch`;
/// * symmetry of disjointness: `classify(a, b) == Disjoint ⇔ classify(b, a) == Disjoint`;
/// * exact open/closed boundary handling; NaN / ∞ bounds are rejected.
pub fn classify(src: &DomainBound, dst: &DomainBound) -> Result<DomainCompat, DomainError> {
    src.validate()?;
    dst.validate()?;
    let guard = || DomainCompat::PartialOverlap {
        guard_required: dst.guard_expr("x"),
    };
    Ok(match (src.shape(), dst.shape()) {
        (Shape::Symbol(a), Shape::Symbol(b)) if a == b => DomainCompat::SymbolicMatch,
        (Shape::Symbol(_), _) | (_, Shape::Symbol(_)) => DomainCompat::SymbolicUnknown,
        (Shape::Interval(a), Shape::Interval(b)) => {
            if a.is_subset_of(&b) {
                DomainCompat::GuaranteedSubset
            } else if a.intersect(&b).is_none() {
                DomainCompat::Disjoint
            } else {
                guard()
            }
        }
        (Shape::Points(ps), Shape::Interval(b)) => {
            let inside = ps.iter().filter(|p| b.contains(**p)).count();
            if inside == ps.len() {
                DomainCompat::GuaranteedSubset
            } else if inside == 0 {
                DomainCompat::Disjoint
            } else {
                guard()
            }
        }
        (Shape::Interval(a), Shape::Points(ps)) => {
            let inside = ps.iter().filter(|p| a.contains(**p)).count();
            let is_point = a.lo.value == a.hi.value;
            if inside == 0 {
                DomainCompat::Disjoint
            } else if is_point {
                // a = [p, p] and p ∈ ps.
                DomainCompat::GuaranteedSubset
            } else {
                guard()
            }
        }
        (Shape::Points(a), Shape::Points(b)) => {
            let inside = a.iter().filter(|p| b.contains(p)).count();
            if inside == a.len() {
                DomainCompat::GuaranteedSubset
            } else if inside == 0 {
                DomainCompat::Disjoint
            } else {
                guard()
            }
        }
        (Shape::Labels(a), Shape::Labels(b)) => {
            let a: BTreeSet<String> = a.iter().map(|s| label_key(s)).collect();
            let b: BTreeSet<String> = b.iter().map(|s| label_key(s)).collect();
            if a.is_subset(&b) {
                DomainCompat::GuaranteedSubset
            } else if a.is_disjoint(&b) {
                DomainCompat::Disjoint
            } else {
                guard()
            }
        }
        (Shape::Labels(a), Shape::Points(b)) | (Shape::Points(b), Shape::Labels(a)) => {
            // Categorical labels never equal numbers; compare raw strings so
            // a mixed set like {"a", "1"} can still meet {"1"}.
            let points: BTreeSet<String> = b.iter().map(|p| fmt_number(*p)).collect();
            let labels: BTreeSet<String> = a.iter().map(|s| label_key(s)).collect();
            let (produced, admitted) = if matches!(src.shape(), Shape::Labels(_)) {
                (&labels, &points)
            } else {
                (&points, &labels)
            };
            if produced.is_disjoint(admitted) {
                DomainCompat::Disjoint
            } else if produced.is_subset(admitted) {
                DomainCompat::GuaranteedSubset
            } else {
                guard()
            }
        }
        (Shape::Labels(_), Shape::Interval(_)) | (Shape::Interval(_), Shape::Labels(_)) => {
            DomainCompat::Disjoint
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn iv(min: Option<f64>, max: Option<f64>, li: bool, ui: bool) -> DomainBound {
        DomainBound::interval(min, max, li, ui)
    }

    fn sample_domains() -> Vec<DomainBound> {
        vec![
            DomainBound::Real,
            DomainBound::Positive,
            DomainBound::NonNegative,
            DomainBound::closed(0.0, 400.0),
            iv(Some(0.0), Some(400.0), false, true),
            iv(Some(0.0), Some(400.0), true, false),
            iv(Some(400.0), None, false, false),
            iv(Some(400.0), None, true, false),
            iv(None, Some(0.0), false, true),
            iv(None, Some(0.0), false, false),
            DomainBound::closed(-5.0, -1.0),
            DomainBound::closed(2.0, 2.0),
            DomainBound::DiscreteSet(vec!["1".into(), "2".into()]),
            DomainBound::DiscreteSet(vec!["2".into()]),
            DomainBound::DiscreteSet(vec!["steel".into(), "aluminium".into()]),
            DomainBound::DiscreteSet(vec!["steel".into()]),
            DomainBound::Predicate("is_prime".into()),
            DomainBound::Predicate("is_even".into()),
        ]
    }

    #[test]
    fn reflexivity_holds_for_every_valid_domain() {
        for d in sample_domains() {
            let c = classify(&d, &d).unwrap();
            assert!(
                matches!(
                    c,
                    DomainCompat::GuaranteedSubset | DomainCompat::SymbolicMatch
                ),
                "{d} vs itself gave {c:?}"
            );
        }
    }

    #[test]
    fn disjointness_is_symmetric() {
        let ds = sample_domains();
        for a in &ds {
            for b in &ds {
                let ab = classify(a, b).unwrap() == DomainCompat::Disjoint;
                let ba = classify(b, a).unwrap() == DomainCompat::Disjoint;
                assert_eq!(ab, ba, "asymmetric disjointness for {a} / {b}");
            }
        }
    }

    #[test]
    fn subset_partial_disjoint_classification() {
        let temp = DomainBound::closed(0.0, 400.0);
        assert_eq!(
            classify(&temp, &DomainBound::NonNegative).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        assert_eq!(
            classify(&temp, &DomainBound::Real).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        // [0, 400] into (0, ∞): 0 is not admissible → guard.
        assert_eq!(
            classify(&temp, &DomainBound::Positive).unwrap(),
            DomainCompat::PartialOverlap {
                guard_required: "x > 0".into()
            }
        );
        assert_eq!(
            classify(&DomainBound::Positive, &temp).unwrap(),
            DomainCompat::PartialOverlap {
                guard_required: "0 <= x <= 400".into()
            }
        );
        assert_eq!(
            classify(&DomainBound::closed(-5.0, -1.0), &DomainBound::NonNegative).unwrap(),
            DomainCompat::Disjoint
        );
    }

    #[test]
    fn open_and_closed_boundaries_are_exact() {
        let closed_at_zero = iv(None, Some(0.0), false, true); // (-∞, 0]
        let open_at_zero = iv(None, Some(0.0), false, false); // (-∞, 0)
        // (-∞,0] meets [0,∞) exactly at 0.
        assert!(matches!(
            classify(&closed_at_zero, &DomainBound::NonNegative).unwrap(),
            DomainCompat::PartialOverlap { .. }
        ));
        // (-∞,0] vs (0,∞): touching but disjoint.
        assert_eq!(
            classify(&closed_at_zero, &DomainBound::Positive).unwrap(),
            DomainCompat::Disjoint
        );
        // (-∞,0) vs [0,∞): disjoint.
        assert_eq!(
            classify(&open_at_zero, &DomainBound::NonNegative).unwrap(),
            DomainCompat::Disjoint
        );
        // (0, 400] ⊆ (0, ∞) and ⊆ [0, 400]; [0, 400] ⊄ (0, 400].
        let half_open = iv(Some(0.0), Some(400.0), false, true);
        assert_eq!(
            classify(&half_open, &DomainBound::Positive).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        assert_eq!(
            classify(&half_open, &DomainBound::closed(0.0, 400.0)).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        assert!(matches!(
            classify(&DomainBound::closed(0.0, 400.0), &half_open).unwrap(),
            DomainCompat::PartialOverlap { .. }
        ));
        // [0, 400) vs [400, ∞): disjoint; [0,400] vs [400,∞): overlap at 400.
        assert_eq!(
            classify(
                &iv(Some(0.0), Some(400.0), true, false),
                &iv(Some(400.0), None, true, false)
            )
            .unwrap(),
            DomainCompat::Disjoint
        );
        assert!(matches!(
            classify(
                &DomainBound::closed(0.0, 400.0),
                &iv(Some(400.0), None, true, false)
            )
            .unwrap(),
            DomainCompat::PartialOverlap { .. }
        ));
    }

    #[test]
    fn nan_infinite_inverted_and_empty_are_rejected() {
        let nan = iv(Some(f64::NAN), Some(1.0), true, true);
        assert_eq!(nan.validate(), Err(DomainError::NanBound));
        assert_eq!(
            classify(&nan, &DomainBound::Real),
            Err(DomainError::NanBound)
        );
        assert_eq!(
            classify(&DomainBound::Real, &nan),
            Err(DomainError::NanBound)
        );
        assert_eq!(
            iv(None, Some(f64::INFINITY), true, true).validate(),
            Err(DomainError::InfiniteBound)
        );
        assert_eq!(
            DomainBound::closed(1.0, 0.0).validate(),
            Err(DomainError::Inverted { min: 1.0, max: 0.0 })
        );
        assert_eq!(
            iv(Some(1.0), Some(1.0), true, false).validate(),
            Err(DomainError::EmptyInterval { value: 1.0 })
        );
        assert!(DomainBound::closed(1.0, 1.0).validate().is_ok());
        assert_eq!(
            DomainBound::DiscreteSet(vec![]).validate(),
            Err(DomainError::EmptySet)
        );
        assert_eq!(
            DomainBound::DiscreteSet(vec!["NaN".into()]).validate(),
            Err(DomainError::NanBound)
        );
        assert_eq!(
            DomainBound::DiscreteSet(vec!["a".into(), "a".into()]).validate(),
            Err(DomainError::DuplicateSetValue("a".into()))
        );
        assert_eq!(
            DomainBound::Predicate(" ".into()).validate(),
            Err(DomainError::EmptyPredicate)
        );
        assert!(!DomainBound::Real.contains(f64::NAN));
    }

    #[test]
    fn discrete_sets_and_predicates() {
        let set12 = DomainBound::DiscreteSet(vec!["1".into(), "2".into()]);
        assert_eq!(
            classify(&set12, &DomainBound::Positive).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        assert!(matches!(
            classify(&set12, &DomainBound::closed(1.5, 3.0)).unwrap(),
            DomainCompat::PartialOverlap { .. }
        ));
        assert_eq!(
            classify(&set12, &DomainBound::closed(5.0, 6.0)).unwrap(),
            DomainCompat::Disjoint
        );
        assert_eq!(
            classify(&DomainBound::closed(2.0, 2.0), &set12).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        // numeric strings compare as numbers
        let set_float = DomainBound::DiscreteSet(vec!["1.0".into()]);
        assert_eq!(
            classify(&set_float, &set12).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        let materials = DomainBound::DiscreteSet(vec!["steel".into(), "aluminium".into()]);
        assert_eq!(
            classify(&materials, &DomainBound::Real).unwrap(),
            DomainCompat::Disjoint
        );
        assert_eq!(
            classify(&DomainBound::DiscreteSet(vec!["steel".into()]), &materials).unwrap(),
            DomainCompat::GuaranteedSubset
        );
        let p = DomainBound::Predicate("is_prime".into());
        assert_eq!(classify(&p, &p).unwrap(), DomainCompat::SymbolicMatch);
        assert_eq!(
            classify(&p, &DomainBound::Predicate("is_even".into())).unwrap(),
            DomainCompat::SymbolicUnknown
        );
        assert_eq!(
            classify(&p, &DomainBound::Real).unwrap(),
            DomainCompat::SymbolicUnknown
        );
    }

    #[test]
    fn scaling_maps_intervals() {
        let d = DomainBound::closed(0.0, 400.0).scaled(-2.0);
        assert_eq!(d, DomainBound::closed(-800.0, 0.0));
        let p = DomainBound::Positive.scaled(1e-3);
        assert_eq!(p, iv(Some(0.0), None, false, false));
        assert!(p.contains(1e-9));
        assert!(!p.contains(0.0));
    }

    #[test]
    fn overflowing_scale_never_widens_a_domain() {
        // Every image point lies beyond f64::MAX: still bounded on the near
        // side, so it stays disjoint from a finite target domain.
        let up = DomainBound::closed(1e300, 1e301).scaled(1e10);
        assert_eq!(up, iv(Some(f64::MAX), None, false, false));
        let down = DomainBound::closed(1e300, 1e301).scaled(-1e10);
        assert_eq!(down, iv(None, Some(-f64::MAX), false, false));
        let unit = DomainBound::closed(0.0, 1.0);
        for d in [&up, &down] {
            assert_eq!(classify(d, &unit).unwrap(), DomainCompat::Disjoint, "{d:?}");
        }
        // Only the far endpoint overflows: the image is unbounded on that side.
        let half = DomainBound::closed(1.0, 1e301).scaled(1e10);
        assert_eq!(half, iv(Some(1e10), None, true, false));
    }

    #[test]
    fn guards_and_lean_predicates() {
        assert_eq!(
            iv(Some(0.0), Some(0.02), true, false).guard_expr("eps"),
            "0 <= eps < 0.02"
        );
        assert_eq!(
            DomainBound::closed(0.0, 400.0)
                .lean_predicate("dT")
                .unwrap(),
            "0 ≤ dT ∧ dT ≤ 400"
        );
        assert_eq!(DomainBound::Positive.lean_predicate("E").unwrap(), "0 < E");
        assert_eq!(
            DomainBound::closed(-1.5, 0.00005)
                .lean_predicate("x")
                .unwrap(),
            "(-1.5) ≤ x ∧ x ≤ 0.00005"
        );
        assert_eq!(DomainBound::Real.lean_predicate("x").unwrap(), "True");
        assert!(
            DomainBound::Predicate("p".into())
                .lean_predicate("x")
                .is_none()
        );
    }

    #[test]
    fn serde_shape_is_adjacently_tagged() {
        let json = serde_json::to_string(&DomainBound::closed(0.0, 400.0)).unwrap();
        assert_eq!(
            json,
            r#"{"kind":"interval","value":{"min":0.0,"max":400.0,"min_inclusive":true,"max_inclusive":true}}"#
        );
        let pos: DomainBound = serde_json::from_str(r#"{"kind":"positive"}"#).unwrap();
        assert_eq!(pos, DomainBound::Positive);
        let half: DomainBound =
            serde_json::from_str(r#"{"kind":"interval","value":{"min":0}}"#).unwrap();
        assert_eq!(half, iv(Some(0.0), None, true, true));
        let set: DomainBound =
            serde_json::from_str(r#"{"kind":"discrete_set","value":["a","b"]}"#).unwrap();
        assert_eq!(set, DomainBound::DiscreteSet(vec!["a".into(), "b".into()]));
    }
}
