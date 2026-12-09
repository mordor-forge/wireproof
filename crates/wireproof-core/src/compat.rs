//! Interface & domain compatibility ranker and proof-reuse closure.
//!
//! The naive untyped baseline would consider every `(output, input)` pair of
//! distinct maps a candidate connection. The typed ranker prunes pairs whose
//! dimensions differ, whose domains are disjoint, or whose numeric assumptions
//! contradict each other, then scores the survivors.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::domain::{self, DomainCompat, Endpoint, RealInterval};
use crate::graph::{LawMap, Port};

/// A feasible typed connection `src_map.src_port -> dst_map.dst_port`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConnectionCandidate {
    /// Producer map id.
    pub src_map: String,
    /// Producer output port.
    pub src_port: String,
    /// Consumer map id.
    pub dst_map: String,
    /// Consumer input port.
    pub dst_port: String,
    /// Producer domain tag, when declared.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub src_domain: Option<String>,
    /// Consumer domain tag, when declared.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dst_domain: Option<String>,
    /// Shared dimension (display form).
    pub dimension: String,
    /// Domain classification of the connection.
    pub compat: DomainCompat,
    /// Ranking score (higher is better).
    pub score: f64,
    /// Why the score is what it is.
    pub rationale: Vec<String>,
}

impl ConnectionCandidate {
    /// `src.port -> dst.port`.
    pub fn describe(&self) -> String {
        format!(
            "{}.{} -> {}.{}",
            self.src_map, self.src_port, self.dst_map, self.dst_port
        )
    }
}

/// How many certified results can be reused without writing new proofs.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProofReuseClosure {
    /// Certified single-map laws present in the registry.
    pub certified_laws: usize,
    /// Feasible 2-map chains between certified laws with `GuaranteedSubset` interfaces.
    pub certified_chains: usize,
    /// `certified_laws + certified_chains`.
    pub reusable_total: usize,
    /// `reusable_total / certified_laws` (0 when nothing is certified).
    pub reuse_multiplier: f64,
    /// The certified chains, as `src.port -> dst.port`.
    pub chains: Vec<String>,
}

/// Output of [`rank_connections`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CompatibilityReport {
    /// Number of distinct maps considered.
    pub map_count: usize,
    /// Naive untyped baseline: every output × every input of a different map.
    pub total_untyped_pairs: usize,
    /// Pairs pruned for dimension mismatch.
    pub dimension_pruned: usize,
    /// Pairs pruned for disjoint domains.
    pub domain_pruned: usize,
    /// Pairs pruned for contradictory numeric assumptions.
    pub assumption_pruned: usize,
    /// Pairs that survived every typed check.
    pub feasible_checked: usize,
    /// `1 - feasible_checked / total_untyped_pairs` (0 when there are no pairs).
    pub pruning_efficiency: f64,
    /// Feasible candidates, best first (possibly truncated to `top`).
    pub ranked: Vec<ConnectionCandidate>,
    /// Proof-reuse closure over the certified maps.
    pub closure: ProofReuseClosure,
}

/// Options controlling [`rank_connections_with_options`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RankOptions {
    /// Keep only the best `N` candidates in `ranked`.
    pub top: Option<usize>,
    /// Keep only pairs whose producer and consumer declare distinct non-empty
    /// `domain_tag` labels.
    pub cross_domain_only: bool,
}

fn is_cross_domain(src: &LawMap, dst: &LawMap) -> bool {
    match (src.domain_tag.as_deref(), dst.domain_tag.as_deref()) {
        (Some(a), Some(b)) => !a.is_empty() && !b.is_empty() && a != b,
        _ => false,
    }
}

/// Ranks candidate connections among `maps`. `certified` holds the ids of maps
/// with a passing proof certificate; `top` truncates `ranked`.
pub fn rank_connections(
    maps: &[LawMap],
    certified: &BTreeSet<String>,
    top: Option<usize>,
) -> CompatibilityReport {
    rank_connections_with_options(
        maps,
        certified,
        &RankOptions {
            top,
            cross_domain_only: false,
        },
    )
}

/// Ranks candidate connections among `maps` using `options`.
pub fn rank_connections_with_options(
    maps: &[LawMap],
    certified: &BTreeSet<String>,
    options: &RankOptions,
) -> CompatibilityReport {
    let mut by_id: BTreeMap<&str, &LawMap> = BTreeMap::new();
    for m in maps {
        by_id.entry(m.id.as_str()).or_insert(m);
    }
    let constraints: BTreeMap<&str, SymbolConstraints> = by_id
        .iter()
        .map(|(id, m)| (*id, SymbolConstraints::from_map(m)))
        .collect();

    let mut total = 0usize;
    let (mut dim_pruned, mut dom_pruned, mut asm_pruned) = (0usize, 0usize, 0usize);
    let mut feasible = Vec::new();
    for (src_id, src) in &by_id {
        for out in &src.outputs {
            for (dst_id, dst) in &by_id {
                if src_id == dst_id {
                    continue;
                }
                if options.cross_domain_only && !is_cross_domain(src, dst) {
                    continue;
                }
                for inp in &dst.inputs {
                    total += 1;
                    if !out.dimension.is_compatible(&inp.dimension) {
                        dim_pruned += 1;
                        continue;
                    }
                    let compat = match domain::classify(&out.domain, &inp.domain) {
                        Ok(DomainCompat::Disjoint) | Err(_) => {
                            dom_pruned += 1;
                            continue;
                        }
                        Ok(c) => c,
                    };
                    if contradicts(&constraints[src_id], out, &constraints[dst_id], inp) {
                        asm_pruned += 1;
                        continue;
                    }
                    feasible.push(score(src, out, dst, inp, compat));
                }
            }
        }
    }

    feasible.sort_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.src_map.cmp(&b.src_map))
            .then_with(|| a.src_port.cmp(&b.src_port))
            .then_with(|| a.dst_map.cmp(&b.dst_map))
            .then_with(|| a.dst_port.cmp(&b.dst_port))
    });

    let certified_laws = by_id.keys().filter(|id| certified.contains(**id)).count();
    let chains: Vec<String> = feasible
        .iter()
        .filter(|c| {
            c.compat == DomainCompat::GuaranteedSubset
                && certified.contains(&c.src_map)
                && certified.contains(&c.dst_map)
        })
        .map(ConnectionCandidate::describe)
        .collect();
    let reusable_total = certified_laws + chains.len();
    let closure = ProofReuseClosure {
        certified_laws,
        certified_chains: chains.len(),
        reusable_total,
        reuse_multiplier: if certified_laws == 0 {
            0.0
        } else {
            reusable_total as f64 / certified_laws as f64
        },
        chains,
    };

    let feasible_checked = feasible.len();
    let pruning_efficiency = if total == 0 {
        0.0
    } else {
        1.0 - feasible_checked as f64 / total as f64
    };
    if let Some(n) = options.top {
        feasible.truncate(n);
    }
    CompatibilityReport {
        map_count: by_id.len(),
        total_untyped_pairs: total,
        dimension_pruned: dim_pruned,
        domain_pruned: dom_pruned,
        assumption_pruned: asm_pruned,
        feasible_checked,
        pruning_efficiency,
        ranked: feasible,
        closure,
    }
}

fn score(
    src: &LawMap,
    out: &Port,
    dst: &LawMap,
    inp: &Port,
    compat: DomainCompat,
) -> ConnectionCandidate {
    let mut rationale = Vec::new();
    let mut s: f64 = match &compat {
        DomainCompat::GuaranteedSubset => 1.0,
        DomainCompat::SymbolicMatch => 0.9,
        DomainCompat::PartialOverlap { .. } => 0.6,
        DomainCompat::SymbolicUnknown => 0.4,
        DomainCompat::Disjoint => 0.0,
    };
    rationale.push(format!("domain {}", compat.label()));
    if !out.dimension.is_dimensionless() {
        s += 0.2;
        rationale.push(format!("non-trivial dimension {}", out.dimension));
    }
    if out.symbol == inp.symbol || out.name == inp.name {
        s += 0.25;
        rationale.push("matching symbol".to_string());
    }
    if !out.unit_label.is_empty() && out.unit_label == inp.unit_label {
        s += 0.05;
        rationale.push("matching unit label".to_string());
    }
    if is_cross_domain(src, dst) {
        if let (Some(a), Some(b)) = (&src.domain_tag, &dst.domain_tag) {
            rationale.push(format!("cross-domain: {a} -> {b}"));
        }
    }
    ConnectionCandidate {
        src_map: src.id.clone(),
        src_port: out.name.clone(),
        dst_map: dst.id.clone(),
        dst_port: inp.name.clone(),
        src_domain: src.domain_tag.clone(),
        dst_domain: dst.domain_tag.clone(),
        dimension: out.dimension.to_string(),
        compat,
        score: (s * 1000.0).round() / 1000.0,
        rationale,
    }
}

/// Numeric constraints per symbol derived from a map's assumptions.
#[derive(Debug, Default)]
struct SymbolConstraints {
    /// `None` value means the assumptions on that symbol are self-contradictory.
    by_symbol: BTreeMap<String, Option<RealInterval>>,
}

impl SymbolConstraints {
    fn from_map(map: &LawMap) -> Self {
        let mut by_symbol: BTreeMap<String, Option<RealInterval>> = BTreeMap::new();
        for a in &map.assumptions {
            let Some((sym, iv)) = parse_assumption(&a.expression) else {
                continue;
            };
            let entry = by_symbol.entry(sym).or_insert(Some(RealInterval::real()));
            *entry = entry.and_then(|cur| cur.intersect(&iv));
        }
        Self { by_symbol }
    }

    /// Effective interval for `port` (domain ∩ assumptions); `None` if empty.
    fn effective(&self, port: &Port) -> Option<Option<RealInterval>> {
        let dom = port.domain.as_interval()?;
        Some(match self.by_symbol.get(&port.symbol) {
            None => Some(dom),
            Some(None) => None,
            Some(Some(iv)) => dom.intersect(iv),
        })
    }
}

fn contradicts(sc: &SymbolConstraints, out: &Port, dc: &SymbolConstraints, inp: &Port) -> bool {
    match (sc.effective(out), dc.effective(inp)) {
        (Some(None), _) | (_, Some(None)) => true,
        (Some(Some(a)), Some(Some(b))) => a.intersect(&b).is_none(),
        _ => false,
    }
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Ident(String),
    Num(f64),
    Op(&'static str),
}

fn tokenize(expr: &str) -> Option<Vec<Tok>> {
    let chars: Vec<char> = expr.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c.is_alphabetic() || c == '_' {
            let start = i;
            while i < chars.len()
                && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '\'')
            {
                i += 1;
            }
            out.push(Tok::Ident(chars[start..i].iter().collect()));
        } else if c.is_ascii_digit()
            || c == '.'
            || (c == '-'
                && chars
                    .get(i + 1)
                    .is_some_and(|n| n.is_ascii_digit() || *n == '.'))
        {
            let start = i;
            i += 1;
            while i < chars.len()
                && (chars[i].is_ascii_digit()
                    || chars[i] == '.'
                    || chars[i] == 'e'
                    || chars[i] == 'E'
                    || ((chars[i] == '-' || chars[i] == '+') && matches!(chars[i - 1], 'e' | 'E')))
            {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            let v: f64 = s.parse().ok()?;
            if !v.is_finite() {
                return None;
            }
            out.push(Tok::Num(v));
        } else {
            let two: String = chars[i..chars.len().min(i + 2)].iter().collect();
            let (op, len) = match two.as_str() {
                "<=" => ("<=", 2),
                ">=" => (">=", 2),
                "==" => ("=", 2),
                _ => match c {
                    '<' => ("<", 1),
                    '>' => (">", 1),
                    '=' => ("=", 1),
                    '≤' => ("<=", 1),
                    '≥' => (">=", 1),
                    _ => return None,
                },
            };
            out.push(Tok::Op(op));
            i += len;
        }
    }
    Some(out)
}

/// Interval of values `x` satisfying `x op v`.
fn half_line(op: &str, v: f64) -> RealInterval {
    let at = |inclusive| Endpoint {
        value: v,
        inclusive,
    };
    let real = RealInterval::real();
    match op {
        "<" => RealInterval {
            lo: real.lo,
            hi: at(false),
        },
        "<=" => RealInterval {
            lo: real.lo,
            hi: at(true),
        },
        ">" => RealInterval {
            lo: at(false),
            hi: real.hi,
        },
        ">=" => RealInterval {
            lo: at(true),
            hi: real.hi,
        },
        _ => RealInterval::point(v),
    }
}

fn mirror(op: &'static str) -> &'static str {
    match op {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        other => other,
    }
}

/// Parses `sym op num`, `num op sym` or `num op sym op num` into an interval
/// constraint on `sym`. Anything else (products, prose) is ignored.
pub(crate) fn parse_assumption(expr: &str) -> Option<(String, RealInterval)> {
    let toks = tokenize(expr)?;
    match toks.as_slice() {
        [Tok::Ident(s), Tok::Op(op), Tok::Num(v)] => Some((s.clone(), half_line(op, *v))),
        [Tok::Num(v), Tok::Op(op), Tok::Ident(s)] => Some((s.clone(), half_line(mirror(op), *v))),
        [
            Tok::Num(a),
            Tok::Op(op1),
            Tok::Ident(s),
            Tok::Op(op2),
            Tok::Num(b),
        ] => {
            let lo = half_line(mirror(op1), *a);
            let hi = half_line(op2, *b);
            Some((s.clone(), lo.intersect(&hi)?))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dimension::Dimension;
    use crate::domain::DomainBound;
    use crate::graph::Assumption;
    use crate::graph::tests::{law, port};

    fn registry() -> Vec<LawMap> {
        vec![
            law(
                "thermal_expansion",
                vec![
                    port(
                        "alpha",
                        Dimension::thermal_expansion_coefficient(),
                        DomainBound::Positive,
                    ),
                    port(
                        "dT",
                        Dimension::temperature(),
                        DomainBound::closed(0.0, 400.0),
                    ),
                ],
                vec![port(
                    "eps_th",
                    Dimension::dimensionless(),
                    DomainBound::closed(0.0, 0.02),
                )],
            ),
            law(
                "stiffening",
                vec![
                    port("D0", Dimension::flexural_rigidity(), DomainBound::Positive),
                    port(
                        "eps_th",
                        Dimension::dimensionless(),
                        DomainBound::closed(0.0, 0.02),
                    ),
                ],
                vec![port(
                    "D_eff",
                    Dimension::flexural_rigidity(),
                    DomainBound::Positive,
                )],
            ),
            law(
                "rigidity",
                vec![
                    port("E", Dimension::pressure(), DomainBound::Positive),
                    port(
                        "I",
                        Dimension::second_moment_of_area(),
                        DomainBound::Positive,
                    ),
                ],
                vec![port(
                    "D",
                    Dimension::flexural_rigidity(),
                    DomainBound::Positive,
                )],
            ),
            law(
                "deflection",
                vec![
                    port("F", Dimension::force(), DomainBound::NonNegative),
                    port("L", Dimension::length(), DomainBound::Positive),
                    port("D", Dimension::flexural_rigidity(), DomainBound::Positive),
                ],
                vec![port("delta", Dimension::length(), DomainBound::NonNegative)],
            ),
        ]
    }

    #[test]
    fn pruning_counts_are_exact() {
        let maps = registry();
        let r = rank_connections(&maps, &BTreeSet::new(), None);
        // Baseline: every output paired with every input of every other map.
        let inputs_total: usize = maps.iter().map(|m| m.inputs.len()).sum();
        let expected_total: usize = maps
            .iter()
            .map(|m| m.outputs.len() * (inputs_total - m.inputs.len()))
            .sum();
        assert_eq!(r.total_untyped_pairs, expected_total);
        assert_eq!(r.map_count, 4);
        // Self-connections (stiffening.D_eff -> stiffening.D0) are excluded.
        let got: BTreeSet<String> = r.ranked.iter().map(ConnectionCandidate::describe).collect();
        let want: BTreeSet<String> = [
            "thermal_expansion.eps_th -> stiffening.eps_th",
            "stiffening.D_eff -> deflection.D",
            "rigidity.D -> stiffening.D0",
            "rigidity.D -> deflection.D",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        assert_eq!(got, want);
        assert_eq!(r.feasible_checked, 4);
        assert_eq!(
            r.dimension_pruned + r.domain_pruned + r.assumption_pruned + r.feasible_checked,
            r.total_untyped_pairs
        );
        let eff = 1.0 - 4.0 / expected_total as f64;
        assert!((r.pruning_efficiency - eff).abs() < 1e-12);
    }

    #[test]
    fn ranking_prefers_symbol_and_dimension_matches() {
        let r = rank_connections(&registry(), &BTreeSet::new(), Some(2));
        assert_eq!(r.ranked.len(), 2);
        assert_eq!(r.feasible_checked, 4);
        // rigidity.D -> deflection.D: subset + dimension + symbol match.
        assert_eq!(r.ranked[0].describe(), "rigidity.D -> deflection.D");
        assert!((r.ranked[0].score - 1.45).abs() < 1e-9);
    }

    #[test]
    fn disjoint_domains_and_contradictory_assumptions_are_pruned() {
        let mut maps = registry();
        // Expansion only produces strains in [0.1, 0.2]; stiffening admits [0, 0.02].
        maps[0].outputs[0].domain = DomainBound::closed(0.1, 0.2);
        let r = rank_connections(&maps, &BTreeSet::new(), None);
        assert_eq!(r.domain_pruned, 1);
        assert_eq!(r.feasible_checked, 3);

        let mut maps = registry();
        maps[1].assumptions.push(Assumption {
            id: "strain_floor".into(),
            expression: "eps_th >= 0.015".into(),
            description: String::new(),
        });
        maps[0].assumptions.push(Assumption {
            id: "strain_cap".into(),
            expression: "0 <= eps_th <= 0.01".into(),
            description: String::new(),
        });
        let r = rank_connections(&maps, &BTreeSet::new(), None);
        assert_eq!(r.assumption_pruned, 1);
        assert!(
            !r.ranked
                .iter()
                .any(|c| c.describe() == "thermal_expansion.eps_th -> stiffening.eps_th")
        );
    }

    #[test]
    fn proof_reuse_closure_math() {
        let maps = registry();
        let none = rank_connections(&maps, &BTreeSet::new(), None);
        assert_eq!(none.closure.certified_laws, 0);
        assert_eq!(none.closure.reuse_multiplier, 0.0);

        let all: BTreeSet<String> = maps.iter().map(|m| m.id.clone()).collect();
        let r = rank_connections(&maps, &all, None);
        // All four feasible connections are GuaranteedSubset.
        assert_eq!(r.closure.certified_laws, 4);
        assert_eq!(r.closure.certified_chains, 4);
        assert_eq!(r.closure.reusable_total, 8);
        assert!((r.closure.reuse_multiplier - 2.0).abs() < 1e-12);

        // Certify only rigidity + deflection: one chain.
        let two: BTreeSet<String> = ["rigidity", "deflection"].map(String::from).into();
        let r = rank_connections(&maps, &two, None);
        assert_eq!(r.closure.certified_laws, 2);
        assert_eq!(
            r.closure.chains,
            vec!["rigidity.D -> deflection.D".to_string()]
        );
        assert!((r.closure.reuse_multiplier - 1.5).abs() < 1e-12);

        // A partial-overlap interface is feasible but not proof-reusable.
        let mut maps = registry();
        maps[3].inputs[2].domain = DomainBound::closed(1.0, 1e12);
        let r = rank_connections(&maps, &two, None);
        assert_eq!(r.closure.certified_chains, 0);
        assert!(
            r.ranked
                .iter()
                .any(|c| matches!(c.compat, DomainCompat::PartialOverlap { .. }))
        );
    }

    #[test]
    fn assumption_parser() {
        let (s, iv) = parse_assumption("alpha > 0").unwrap();
        assert_eq!(s, "alpha");
        assert!(!iv.contains(0.0) && iv.contains(1e-9));
        let (s, iv) = parse_assumption("0 <= dT <= 400").unwrap();
        assert_eq!(s, "dT");
        assert!(iv.contains(0.0) && iv.contains(400.0) && !iv.contains(400.1));
        let (_, iv) = parse_assumption("-1.5e-3 < x").unwrap();
        assert!(!iv.contains(-1.5e-3) && iv.contains(0.0));
        let (_, iv) = parse_assumption("k ≥ 0").unwrap();
        assert!(iv.contains(0.0) && !iv.contains(-1.0));
        assert!(parse_assumption("k * eps > -1").is_none());
        assert!(parse_assumption("small deflection").is_none());
        assert!(parse_assumption("5 < x < 1").is_none());
    }

    #[test]
    fn cross_domain_filter_keeps_distinct_tagged_bridges_and_exact_counts() {
        let mut maps = registry();
        maps[0].domain_tag = Some("thermal".into());
        maps[1].domain_tag = Some("thermal".into());
        maps[2].domain_tag = Some("structural".into());
        maps[3].domain_tag = Some("structural".into());
        let r = rank_connections_with_options(
            &maps,
            &BTreeSet::new(),
            &RankOptions {
                top: None,
                cross_domain_only: true,
            },
        );
        assert_eq!(
            r.dimension_pruned + r.domain_pruned + r.assumption_pruned + r.feasible_checked,
            r.total_untyped_pairs
        );
        let got: BTreeSet<String> = r.ranked.iter().map(ConnectionCandidate::describe).collect();
        let want: BTreeSet<String> = [
            "stiffening.D_eff -> deflection.D",
            "rigidity.D -> stiffening.D0",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        assert_eq!(got, want);
        assert!(
            r.ranked
                .iter()
                .all(|c| c.src_domain.is_some() && c.src_domain != c.dst_domain)
        );
    }

    #[test]
    fn deterministic_output() {
        let a = rank_connections(&registry(), &BTreeSet::new(), None);
        let mut rev = registry();
        rev.reverse();
        let b = rank_connections(&rev, &BTreeSet::new(), None);
        assert_eq!(a, b);
    }
}
