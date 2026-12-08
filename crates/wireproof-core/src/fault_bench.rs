//! Fault-injection benchmark for the static validator.
//!
//! Starting from a valid composition, the benchmark applies one semantics-
//! preserving rewrite (which must still validate: no false positive) and a
//! deterministic suite of single injected faults (each must be detected with
//! its specific [`IssueCode`]).

use serde::{Deserialize, Serialize};

use crate::dimension::Dimension;
use crate::domain::DomainBound;
use crate::graph::{Composition, IssueCode, Wire, validate_composition};

/// Kinds of injected faults.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FaultKind {
    /// 1. A wire's consumer port gets an incompatible dimension.
    DimensionMismatch,
    /// 2. A wire's producer and consumer domains are made disjoint.
    DisjointDomain,
    /// 3. A wire references a port that does not exist.
    DanglingPort,
    /// 4. A required input loses its only driver.
    MissingInput,
    /// 5. A node instance id is duplicated.
    DuplicateNodeId,
    /// 6. A back-edge closes an undeclared cycle.
    UndeclaredCycle,
    /// 7a. A domain bound becomes NaN.
    NanDomainBound,
    /// 7b. A domain interval is inverted (`min > max`).
    InvertedDomainInterval,
}

impl FaultKind {
    /// All kinds, in benchmark order.
    pub const ALL: [FaultKind; 8] = [
        Self::DimensionMismatch,
        Self::DisjointDomain,
        Self::DanglingPort,
        Self::MissingInput,
        Self::DuplicateNodeId,
        Self::UndeclaredCycle,
        Self::NanDomainBound,
        Self::InvertedDomainInterval,
    ];

    /// The validator code that must be raised for the fault to count as detected.
    pub fn expected_code(self) -> IssueCode {
        match self {
            Self::DimensionMismatch => IssueCode::DimensionMismatch,
            Self::DisjointDomain => IssueCode::DomainDisjoint,
            Self::DanglingPort => IssueCode::UnknownPort,
            Self::MissingInput => IssueCode::MissingRequiredInput,
            Self::DuplicateNodeId => IssueCode::DuplicateNodeId,
            Self::UndeclaredCycle => IssueCode::UndeclaredCycle,
            Self::NanDomainBound | Self::InvertedDomainInterval => IssueCode::InvalidDomain,
        }
    }
}

/// Outcome of one injected fault.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FaultResult {
    /// Fault kind.
    pub kind: FaultKind,
    /// Whether the fault could be injected into this composition.
    pub applicable: bool,
    /// What was changed.
    pub description: String,
    /// Code that must be reported.
    pub expected_code: IssueCode,
    /// Error codes the validator reported.
    pub reported_codes: Vec<IssueCode>,
    /// `expected_code ∈ reported_codes`.
    pub detected: bool,
}

/// Outcome of the equivalent rewrite.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RewriteResult {
    /// What was rewritten.
    pub description: String,
    /// Whether the rewritten composition validated.
    pub passed_validation: bool,
    /// Error codes reported (should be empty).
    pub reported_codes: Vec<IssueCode>,
}

/// Benchmark report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FaultBenchReport {
    /// Composition id.
    pub composition_id: String,
    /// Composition digest.
    pub composition_digest: String,
    /// Whether the unmodified composition validates (required for a meaningful run).
    pub baseline_valid: bool,
    /// Equivalent-rewrite result.
    pub equivalent_rewrite: RewriteResult,
    /// Per-fault results.
    pub faults: Vec<FaultResult>,
    /// Applicable faults.
    pub total_faults: usize,
    /// Detected faults.
    pub detected: usize,
    /// `detected / total_faults` (0 when nothing was applicable).
    pub detection_rate: f64,
    /// 1.0 if the equivalent rewrite was rejected, else 0.0.
    pub false_positive_rate: f64,
    /// `baseline_valid && detection_rate == 1 && false_positive_rate == 0`.
    pub meets_target: bool,
}

/// Runs the fault benchmark on `comp`.
pub fn run_fault_benchmark(comp: &Composition) -> FaultBenchReport {
    let baseline = validate_composition(comp);
    let (rewritten, description) = equivalent_rewrite(comp);
    let rr = validate_composition(&rewritten);
    let equivalent_rewrite = RewriteResult {
        description,
        passed_validation: rr.ok,
        reported_codes: rr.error_codes(),
    };

    let faults: Vec<FaultResult> = FaultKind::ALL
        .iter()
        .map(|kind| match inject(comp, *kind) {
            Some((mutant, description)) => {
                let r = validate_composition(&mutant);
                let reported_codes = r.error_codes();
                FaultResult {
                    kind: *kind,
                    applicable: true,
                    description,
                    expected_code: kind.expected_code(),
                    detected: reported_codes.contains(&kind.expected_code()),
                    reported_codes,
                }
            }
            None => FaultResult {
                kind: *kind,
                applicable: false,
                description: "not applicable to this composition".into(),
                expected_code: kind.expected_code(),
                reported_codes: vec![],
                detected: false,
            },
        })
        .collect();

    let total_faults = faults.iter().filter(|f| f.applicable).count();
    let detected = faults.iter().filter(|f| f.applicable && f.detected).count();
    let detection_rate = if total_faults == 0 {
        0.0
    } else {
        detected as f64 / total_faults as f64
    };
    let false_positive_rate = if equivalent_rewrite.passed_validation {
        0.0
    } else {
        1.0
    };
    FaultBenchReport {
        composition_id: comp.id.clone(),
        composition_digest: comp.content_digest(),
        baseline_valid: baseline.ok,
        meets_target: baseline.ok
            && total_faults > 0
            && detected == total_faults
            && equivalent_rewrite.passed_validation,
        equivalent_rewrite,
        faults,
        total_faults,
        detected,
        detection_rate,
        false_positive_rate,
    }
}

/// Renames every node (`n` → `n__eq`) consistently and reverses node, wire and
/// boundary order. Semantics are unchanged, so validation must still pass.
fn equivalent_rewrite(comp: &Composition) -> (Composition, String) {
    let rename = |s: &str| format!("{s}__eq");
    let mut c = comp.clone();
    for n in &mut c.nodes {
        n.instance_id = rename(&n.instance_id);
    }
    for w in &mut c.wires {
        w.from_node = rename(&w.from_node);
        w.to_node = rename(&w.to_node);
    }
    for r in c
        .boundary_inputs
        .iter_mut()
        .chain(c.boundary_outputs.iter_mut())
    {
        r.node = rename(&r.node);
    }
    c.nodes.reverse();
    c.wires.reverse();
    c.boundary_inputs.reverse();
    c.boundary_outputs.reverse();
    (
        c,
        "renamed every node instance (suffix `__eq`) and reversed node/wire/boundary order".into(),
    )
}

/// First wire whose endpoints both resolve.
fn first_resolved_wire(comp: &Composition) -> Option<(usize, Wire)> {
    comp.wires
        .iter()
        .enumerate()
        .find(|(_, w)| comp.wire_source(w).is_some() && comp.wire_target(w).is_some())
        .map(|(i, w)| (i, w.clone()))
}

fn inject(comp: &Composition, kind: FaultKind) -> Option<(Composition, String)> {
    let mut c = comp.clone();
    match kind {
        FaultKind::DimensionMismatch => {
            let (_, w) = first_resolved_wire(comp)?;
            let map_id = comp.node(&w.to_node)?.map_id.clone();
            let port = c.maps.get_mut(&map_id)?.port_mut(&w.to_port)?;
            let wrong = port.dimension.mul(&Dimension::length()).ok().or_else(|| {
                // Exponent overflow: fall back to a custom tag (always incompatible).
                Some(Dimension::custom("fault_injected"))
            })?;
            port.dimension = wrong;
            Some((
                c,
                format!(
                    "multiplied the dimension of consumer port {}.{} by length",
                    w.to_node, w.to_port
                ),
            ))
        }
        FaultKind::DisjointDomain => {
            let (_, w) = first_resolved_wire(comp)?;
            let s = w
                .scale
                .filter(|s| s.is_finite() && *s != 0.0)
                .unwrap_or(1.0);
            let src_map = comp.node(&w.from_node)?.map_id.clone();
            let dst_map = comp.node(&w.to_node)?.map_id.clone();
            c.maps.get_mut(&src_map)?.port_mut(&w.from_port)?.domain =
                DomainBound::closed(0.0, 1.0);
            let lo = 2.0 * s.abs() + 2.0;
            c.maps.get_mut(&dst_map)?.port_mut(&w.to_port)?.domain =
                DomainBound::closed(lo, lo + 1.0);
            Some((
                c,
                format!(
                    "set producer {}.{} to [0, 1] and consumer {}.{} to [{lo}, {}]",
                    w.from_node,
                    w.from_port,
                    w.to_node,
                    w.to_port,
                    lo + 1.0
                ),
            ))
        }
        FaultKind::DanglingPort => {
            let (i, w) = first_resolved_wire(comp)?;
            c.wires[i].to_port = "__fault_missing_port__".into();
            Some((
                c,
                format!("retargeted wire {} to a non-existent port", w.describe()),
            ))
        }
        FaultKind::MissingInput => {
            let (i, w) = comp.wires.iter().enumerate().find(|(_, w)| {
                comp.wire_target(w).is_some_and(|p| !p.optional)
                    && !comp
                        .boundary_inputs
                        .iter()
                        .any(|r| r.node == w.to_node && r.port == w.to_port)
                    && comp
                        .wires
                        .iter()
                        .filter(|x| x.to_node == w.to_node && x.to_port == w.to_port)
                        .count()
                        == 1
            })?;
            c.wires.remove(i);
            Some((c, format!("removed the only driver wire {}", w.describe())))
        }
        FaultKind::DuplicateNodeId => {
            let n = comp.nodes.first()?.clone();
            let id = n.instance_id.clone();
            c.nodes.push(n);
            Some((c, format!("duplicated node instance `{id}`")))
        }
        FaultKind::UndeclaredCycle => {
            // For the first forward wire a -> b, add b.<first output> ->
            // a.<first input>. Reversing a declared feedback wire would only
            // parallel a forward wire and close no undeclared cycle.
            comp.wires
                .iter()
                .filter(|w| w.feedback.is_none())
                .find_map(|w| {
                    let a = comp.map_of(&w.from_node)?;
                    let b = comp.map_of(&w.to_node)?;
                    let back = Wire::new(
                        w.to_node.clone(),
                        b.outputs.first()?.name.clone(),
                        w.from_node.clone(),
                        a.inputs.first()?.name.clone(),
                    );
                    let desc = format!("added undeclared back-edge {}", back.describe());
                    let mut c = comp.clone();
                    c.wires.push(back);
                    Some((c, desc))
                })
        }
        FaultKind::NanDomainBound | FaultKind::InvertedDomainInterval => {
            let (map_id, port_name) = comp.maps.values().find_map(|m| {
                m.inputs
                    .iter()
                    .chain(&m.outputs)
                    .next()
                    .map(|p| (m.id.clone(), p.name.clone()))
            })?;
            let port = c.maps.get_mut(&map_id)?.port_mut(&port_name)?;
            let (domain, what) = if kind == FaultKind::NanDomainBound {
                (
                    DomainBound::interval(Some(f64::NAN), Some(1.0), true, true),
                    "a NaN lower bound",
                )
            } else {
                (
                    DomainBound::closed(1.0, 0.0),
                    "the inverted interval [1, 0]",
                )
            };
            port.domain = domain;
            Some((c, format!("gave port {map_id}.{port_name} {what}")))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::tests::beam;

    #[test]
    fn beam_benchmark_meets_target() {
        let r = run_fault_benchmark(&beam());
        assert!(r.baseline_valid);
        assert!(
            r.equivalent_rewrite.passed_validation,
            "{:?}",
            r.equivalent_rewrite
        );
        assert_eq!(r.total_faults, 8);
        for f in &r.faults {
            assert!(f.applicable && f.detected, "{f:#?}");
        }
        assert_eq!(r.detection_rate, 1.0);
        assert_eq!(r.false_positive_rate, 0.0);
        assert!(r.meets_target);
    }

    #[test]
    fn undeclared_cycle_is_closed_over_a_forward_wire() {
        use crate::dimension::Dimension;
        use crate::domain::DomainBound;
        use crate::graph::FeedbackSpec;
        // A valid declared feedback loop, listed before the forward wire.
        let mut c = beam();
        c.boundary_inputs.retain(|r| r.port != "I");
        let rig = c.maps.get_mut("beam_rigidity").unwrap();
        rig.inputs[1].dimension = Dimension::length();
        rig.inputs[1].domain = DomainBound::NonNegative;
        let mut back = Wire::new("deflection", "delta", "rigidity", "I");
        back.feedback = Some(FeedbackSpec { max_iterations: 20 });
        c.wires.insert(0, back);
        let r = run_fault_benchmark(&c);
        assert!(r.baseline_valid);
        let cycle = r
            .faults
            .iter()
            .find(|f| f.kind == FaultKind::UndeclaredCycle)
            .unwrap();
        assert!(cycle.applicable && cycle.detected, "{cycle:#?}");
    }

    #[test]
    fn benchmark_is_deterministic() {
        assert_eq!(run_fault_benchmark(&beam()), run_fault_benchmark(&beam()));
    }

    #[test]
    fn wireless_composition_reports_inapplicable_faults() {
        let mut c = beam();
        c.wires.clear();
        c.boundary_inputs
            .push(crate::graph::PortRef::new("deflection", "D"));
        let r = run_fault_benchmark(&c);
        assert!(r.baseline_valid);
        let inapplicable: Vec<FaultKind> = r
            .faults
            .iter()
            .filter(|f| !f.applicable)
            .map(|f| f.kind)
            .collect();
        assert_eq!(
            inapplicable,
            vec![
                FaultKind::DimensionMismatch,
                FaultKind::DisjointDomain,
                FaultKind::DanglingPort,
                FaultKind::MissingInput,
                FaultKind::UndeclaredCycle
            ]
        );
        assert_eq!(r.total_faults, 3);
        assert!(r.meets_target);
    }

    #[test]
    fn invalid_baseline_never_meets_target() {
        let mut c = beam();
        c.boundary_inputs.clear();
        let r = run_fault_benchmark(&c);
        assert!(!r.baseline_valid);
        assert!(!r.meets_target);
        assert_eq!(r.false_positive_rate, 1.0);
    }
}
