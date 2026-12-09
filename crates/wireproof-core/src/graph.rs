//! Law maps, wires, compositions and the static composition validator.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};

use crate::canonical;
use crate::dimension::Dimension;
use crate::domain::{self, DomainBound, DomainCompat};

fn is_false(b: &bool) -> bool {
    !*b
}

/// Where a law map came from (paper, standard, handbook page...).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceRef {
    /// Document title or path.
    pub document: String,
    /// Section / page / equation locator.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub locator: Option<String>,
    /// SHA-256 of the source document, when known.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
}

/// A typed input or output port of a law map.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Port {
    /// Port name, unique within its map.
    pub name: String,
    /// Mathematical symbol (also the Lean binder name).
    pub symbol: String,
    /// Physical dimension.
    pub dimension: Dimension,
    /// Admissible domain.
    pub domain: DomainBound,
    /// Display unit (e.g. `N·m^2`).
    #[serde(default)]
    pub unit_label: String,
    /// Free-text description.
    #[serde(default)]
    pub description: String,
    /// Inputs only: an optional input may be left unwired.
    #[serde(default, skip_serializing_if = "is_false")]
    pub optional: bool,
}

/// A named modelling assumption attached to a law map.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assumption {
    /// Identifier, unique within its map.
    pub id: String,
    /// Expression, e.g. `alpha > 0` or `small deflection`.
    pub expression: String,
    /// Free-text description.
    #[serde(default)]
    pub description: String,
}

/// A reusable physical / mathematical law with typed ports.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LawMap {
    /// Stable identifier (also used as the key in [`Composition::maps`]).
    pub id: String,
    /// Version label.
    pub version: String,
    /// Human-readable name.
    pub name: String,
    /// Input ports.
    pub inputs: Vec<Port>,
    /// Output ports.
    pub outputs: Vec<Port>,
    /// Modelling assumptions.
    #[serde(default)]
    pub assumptions: Vec<Assumption>,
    /// Equation in conventional notation.
    pub equation: String,
    /// Lean 4 term(s) defining the outputs over the input symbols. A single
    /// expression defines the sole output; several outputs use
    /// `sym1 := expr1; sym2 := expr2`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_expr: Option<String>,
    /// Provenance of the law.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<SourceRef>,
    /// Optional domain label (e.g. `cell_biology`, `distributed_systems`)
    /// used to highlight or filter cross-domain bridges in `rank-connections`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub domain_tag: Option<String>,
}

impl LawMap {
    /// Input port by name.
    pub fn input(&self, name: &str) -> Option<&Port> {
        self.inputs.iter().find(|p| p.name == name)
    }

    /// Output port by name.
    pub fn output(&self, name: &str) -> Option<&Port> {
        self.outputs.iter().find(|p| p.name == name)
    }

    /// Any port by name.
    pub fn port(&self, name: &str) -> Option<&Port> {
        self.input(name).or_else(|| self.output(name))
    }

    /// Mutable port by name (inputs first).
    pub fn port_mut(&mut self, name: &str) -> Option<&mut Port> {
        if let Some(i) = self.inputs.iter().position(|p| p.name == name) {
            return self.inputs.get_mut(i);
        }
        self.outputs.iter_mut().find(|p| p.name == name)
    }

    /// SHA-256 of the canonical JSON form.
    pub fn content_digest(&self) -> String {
        canonical::content_digest(self).expect("LawMap serializes to JSON")
    }
}

/// An instance of a law map placed in a composition.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NodeInstance {
    /// Identifier unique within the composition.
    pub instance_id: String,
    /// Key into [`Composition::maps`].
    pub map_id: String,
    /// Display label.
    #[serde(default)]
    pub label: String,
}

/// Marks a wire as an intentional, bounded feedback edge (allowed to close a cycle).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FeedbackSpec {
    /// Iteration bound for the fixed-point loop; must be ≥ 1.
    pub max_iterations: u32,
}

/// A directed connection from an output port to an input port.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Wire {
    /// Producer node.
    pub from_node: String,
    /// Producer output port.
    pub from_port: String,
    /// Consumer node.
    pub to_node: String,
    /// Consumer input port.
    pub to_port: String,
    /// Optional dimensionless unit-conversion factor applied along the wire.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scale: Option<f64>,
    /// Present when the wire is a declared bounded feedback edge.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub feedback: Option<FeedbackSpec>,
}

impl Wire {
    /// Plain wire `from.port -> to.port`.
    pub fn new(
        from_node: impl Into<String>,
        from_port: impl Into<String>,
        to_node: impl Into<String>,
        to_port: impl Into<String>,
    ) -> Self {
        Self {
            from_node: from_node.into(),
            from_port: from_port.into(),
            to_node: to_node.into(),
            to_port: to_port.into(),
            scale: None,
            feedback: None,
        }
    }

    /// `from.port -> to.port` rendering for messages.
    pub fn describe(&self) -> String {
        format!(
            "{}.{} -> {}.{}",
            self.from_node, self.from_port, self.to_node, self.to_port
        )
    }
}

/// A formal claim about a composition, proven in Lean 4.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    /// Lean theorem name (identifier characters only).
    pub id: String,
    /// Human-readable name.
    pub name: String,
    /// The Lean 4 proposition (the theorem type). Statement-locked.
    pub statement_lean: String,
    /// Free-text description.
    #[serde(default)]
    pub description: String,
    /// Assumption ids (`id` or `map_id::id`) the claim relies on.
    #[serde(default)]
    pub required_assumptions: Vec<String>,
    /// Initial tactic proof body (without the leading `by`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_lean: Option<String>,
}

/// Reference to a port of a node instance.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortRef {
    /// Node instance id.
    pub node: String,
    /// Port name.
    pub port: String,
}

impl PortRef {
    /// Constructor.
    pub fn new(node: impl Into<String>, port: impl Into<String>) -> Self {
        Self {
            node: node.into(),
            port: port.into(),
        }
    }
}

/// A typed composition (string diagram) of law-map instances.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Composition {
    /// Identifier.
    pub id: String,
    /// Human-readable name.
    pub name: String,
    /// Node instances.
    pub nodes: Vec<NodeInstance>,
    /// Law maps keyed by map id.
    pub maps: BTreeMap<String, LawMap>,
    /// Wires between node ports.
    pub wires: Vec<Wire>,
    /// Node input ports exposed as composition inputs.
    #[serde(default)]
    pub boundary_inputs: Vec<PortRef>,
    /// Node output ports exposed as composition outputs.
    #[serde(default)]
    pub boundary_outputs: Vec<PortRef>,
    /// Formal claims.
    #[serde(default)]
    pub claims: Vec<Claim>,
    /// Ids of the compositions this one was derived from.
    #[serde(default)]
    pub parent_ids: Vec<String>,
}

impl Composition {
    /// SHA-256 over the canonical JSON form (sorted keys, compact).
    pub fn content_digest(&self) -> String {
        canonical::content_digest(self).expect("Composition serializes to JSON")
    }

    /// Node by instance id (first occurrence).
    pub fn node(&self, instance_id: &str) -> Option<&NodeInstance> {
        self.nodes.iter().find(|n| n.instance_id == instance_id)
    }

    /// Law map of a node instance.
    pub fn map_of(&self, instance_id: &str) -> Option<&LawMap> {
        self.node(instance_id)
            .and_then(|n| self.maps.get(&n.map_id))
    }

    /// Resolves the producer port of a wire.
    pub fn wire_source(&self, wire: &Wire) -> Option<&Port> {
        self.map_of(&wire.from_node)?.output(&wire.from_port)
    }

    /// Resolves the consumer port of a wire.
    pub fn wire_target(&self, wire: &Wire) -> Option<&Port> {
        self.map_of(&wire.to_node)?.input(&wire.to_port)
    }

    /// Longest-path topological layers over non-feedback wires.
    ///
    /// Returns `Err(nodes)` with the (sorted) nodes left on undeclared cycles.
    pub fn topological_layers(&self) -> Result<Vec<Vec<String>>, Vec<String>> {
        let ids: BTreeSet<&str> = self.nodes.iter().map(|n| n.instance_id.as_str()).collect();
        let mut indeg: BTreeMap<&str, usize> = ids.iter().map(|id| (*id, 0)).collect();
        let mut succ: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for w in self.wires.iter().filter(|w| w.feedback.is_none()) {
            let (Some(from), Some(to)) =
                (ids.get(w.from_node.as_str()), ids.get(w.to_node.as_str()))
            else {
                continue;
            };
            succ.entry(from).or_default().push(to);
            *indeg.entry(to).or_default() += 1;
        }
        let mut layer_of: BTreeMap<&str, usize> = BTreeMap::new();
        let mut queue: VecDeque<&str> = indeg
            .iter()
            .filter(|(_, d)| **d == 0)
            .map(|(id, _)| *id)
            .collect();
        for id in &queue {
            layer_of.insert(id, 0);
        }
        while let Some(n) = queue.pop_front() {
            let l = layer_of[n];
            for m in succ.get(n).map(Vec::as_slice).unwrap_or_default() {
                let e = layer_of.entry(m).or_insert(0);
                *e = (*e).max(l + 1);
                let d = indeg.get_mut(m).expect("successor is a known node");
                *d -= 1;
                if *d == 0 {
                    queue.push_back(m);
                }
            }
        }
        let stuck: Vec<String> = indeg
            .iter()
            .filter(|(_, d)| **d > 0)
            .map(|(id, _)| (*id).to_string())
            .collect();
        if !stuck.is_empty() {
            return Err(stuck);
        }
        let depth = layer_of.values().copied().max().map_or(0, |m| m + 1);
        let mut layers = vec![Vec::new(); depth];
        for (id, l) in layer_of {
            layers[l].push(id.to_string());
        }
        Ok(layers)
    }
}

/// Severity of a validation finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Severity {
    /// The composition is invalid.
    Error,
    /// The composition is valid but needs attention (e.g. a runtime guard).
    Warning,
}

/// Machine-readable validation finding codes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IssueCode {
    /// The composition has no nodes.
    EmptyComposition,
    /// An id / name is empty.
    EmptyIdentifier,
    /// Two node instances share an id.
    DuplicateNodeId,
    /// Two ports of one map share a name.
    DuplicatePortName,
    /// Two assumptions of one map share an id.
    DuplicateAssumptionId,
    /// `maps` key differs from the map's own id.
    MapKeyMismatch,
    /// A node references a map id that is not present.
    UnknownMap,
    /// A map is never instantiated.
    UnusedMap,
    /// A wire / boundary reference names a node that does not exist.
    UnknownNode,
    /// A wire references a port that does not exist on the node's map.
    UnknownPort,
    /// A wire starts at an input or ends at an output.
    WrongPortDirection,
    /// The same wire is listed twice.
    DuplicateWire,
    /// A required input has no driver (wire or boundary input).
    MissingRequiredInput,
    /// An input has more than one driver.
    ConflictingInputDriver,
    /// Non-feedback wires form a cycle.
    UndeclaredCycle,
    /// A feedback wire has a zero iteration bound.
    InvalidFeedback,
    /// Wire endpoints have different dimensions.
    DimensionMismatch,
    /// No produced value is admissible at the consumer.
    DomainDisjoint,
    /// Only some produced values are admissible: a runtime guard is required.
    DomainGuardRequired,
    /// Symbolic domains that cannot be compared.
    DomainSymbolicUnknown,
    /// A domain has NaN / ∞ / inverted / empty bounds.
    InvalidDomain,
    /// A wire scale is zero, NaN or infinite.
    InvalidScale,
    /// A boundary reference is not a port of the right direction.
    InvalidBoundaryRef,
    /// Two claims share an id.
    DuplicateClaimId,
    /// A claim id is not a valid Lean identifier.
    InvalidClaimId,
    /// A claim statement is empty.
    EmptyClaimStatement,
    /// A claim requires an assumption no map declares.
    UnknownAssumption,
    /// A standalone law map declares no output.
    MissingOutput,
}

/// One validation finding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationIssue {
    /// Finding code.
    pub code: IssueCode,
    /// Severity.
    pub severity: Severity,
    /// Where (node / wire / map / port).
    pub location: String,
    /// Explanation.
    pub message: String,
}

/// Result of [`validate_composition`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationReport {
    /// Composition id.
    pub composition_id: String,
    /// Composition content digest.
    pub composition_digest: String,
    /// True iff there are no error-severity issues.
    pub ok: bool,
    /// Number of errors.
    pub error_count: usize,
    /// Number of warnings.
    pub warning_count: usize,
    /// All findings, in deterministic discovery order.
    pub issues: Vec<ValidationIssue>,
}

impl ValidationReport {
    /// Whether an issue with `code` (any severity) was reported.
    pub fn has(&self, code: IssueCode) -> bool {
        self.issues.iter().any(|i| i.code == code)
    }

    /// Whether an error-severity issue with `code` was reported.
    pub fn has_error(&self, code: IssueCode) -> bool {
        self.issues
            .iter()
            .any(|i| i.code == code && i.severity == Severity::Error)
    }

    /// Codes of error-severity issues (sorted, deduplicated).
    pub fn error_codes(&self) -> Vec<IssueCode> {
        let set: BTreeSet<IssueCode> = self
            .issues
            .iter()
            .filter(|i| i.severity == Severity::Error)
            .map(|i| i.code)
            .collect();
        set.into_iter().collect()
    }
}

/// True for `[A-Za-z_][A-Za-z0-9_']*` (a conservative Lean identifier).
pub fn is_lean_ident(s: &str) -> bool {
    let mut chars = s.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

struct Collector {
    issues: Vec<ValidationIssue>,
}

impl Collector {
    fn push(
        &mut self,
        severity: Severity,
        code: IssueCode,
        location: impl Into<String>,
        message: impl Into<String>,
    ) {
        self.issues.push(ValidationIssue {
            code,
            severity,
            location: location.into(),
            message: message.into(),
        });
    }
    fn error(&mut self, code: IssueCode, location: impl Into<String>, message: impl Into<String>) {
        self.push(Severity::Error, code, location, message);
    }
    fn warn(&mut self, code: IssueCode, location: impl Into<String>, message: impl Into<String>) {
        self.push(Severity::Warning, code, location, message);
    }
}

/// The per-map checks shared by [`validate_composition`] and
/// [`validate_law_map`]: non-empty id, ports with names and symbols, unique
/// port names, well-formed domains, unique assumption ids.
fn check_map(c: &mut Collector, loc: &str, map: &LawMap) {
    if map.id.trim().is_empty() {
        c.error(IssueCode::EmptyIdentifier, loc, "map id is empty");
    }
    let mut names = BTreeSet::new();
    for port in map.inputs.iter().chain(&map.outputs) {
        if port.name.trim().is_empty() || port.symbol.trim().is_empty() {
            c.error(
                IssueCode::EmptyIdentifier,
                loc,
                "port with empty name or symbol",
            );
        }
        if !names.insert(port.name.as_str()) {
            c.error(
                IssueCode::DuplicatePortName,
                format!("{loc}.{}", port.name),
                format!("port name `{}` is declared more than once", port.name),
            );
        }
        if let Err(e) = port.domain.validate() {
            c.error(
                IssueCode::InvalidDomain,
                format!("{loc}.{}", port.name),
                format!("invalid domain {}: {e}", port.domain),
            );
        }
    }
    let mut ids = BTreeSet::new();
    for a in &map.assumptions {
        if !ids.insert(a.id.as_str()) {
            c.error(
                IssueCode::DuplicateAssumptionId,
                loc,
                format!("assumption id `{}` is declared more than once", a.id),
            );
        }
    }
}

/// Statically validates a standalone law map, as it is registered or
/// extracted from a document.
///
/// Runs the per-map checks of [`validate_composition`] plus two that matter
/// for a map on its own: a non-empty name and at least one output. Every
/// finding is an error; an empty result means the map is valid.
pub fn validate_law_map(map: &LawMap) -> Vec<ValidationIssue> {
    let mut c = Collector { issues: Vec::new() };
    let loc = format!("map {}", map.id);
    check_map(&mut c, &loc, map);
    if map.name.trim().is_empty() {
        c.error(IssueCode::EmptyIdentifier, &loc, "map name is empty");
    }
    if map.outputs.is_empty() {
        c.error(
            IssueCode::MissingOutput,
            &loc,
            "a law map needs at least one output",
        );
    }
    c.issues
}

/// Statically validates a composition.
///
/// Checks: unique node ids and port names, known maps, valid wire endpoints
/// and directions, every required input driven exactly once, no undeclared
/// cycles (feedback wires must be explicit and bounded), dimensional match and
/// domain admissibility on every wire, no NaN / ∞ / inverted domain bounds,
/// valid wire scales, boundary references and claims.
pub fn validate_composition(comp: &Composition) -> ValidationReport {
    let mut c = Collector { issues: Vec::new() };

    if comp.id.trim().is_empty() {
        c.error(
            IssueCode::EmptyIdentifier,
            "composition",
            "composition id is empty",
        );
    }
    if comp.nodes.is_empty() {
        c.error(
            IssueCode::EmptyComposition,
            "composition",
            "composition has no nodes",
        );
    }

    // ---- maps -----------------------------------------------------------
    let mut all_assumptions: BTreeSet<String> = BTreeSet::new();
    for (key, map) in &comp.maps {
        let loc = format!("map {key}");
        if key != &map.id {
            c.error(
                IssueCode::MapKeyMismatch,
                &loc,
                format!("map stored under key `{key}` declares id `{}`", map.id),
            );
        }
        check_map(&mut c, &loc, map);
        for a in &map.assumptions {
            all_assumptions.insert(a.id.clone());
            all_assumptions.insert(format!("{}::{}", map.id, a.id));
        }
    }

    // ---- nodes ----------------------------------------------------------
    let mut nodes: BTreeMap<&str, &NodeInstance> = BTreeMap::new();
    for node in &comp.nodes {
        let loc = format!("node {}", node.instance_id);
        if node.instance_id.trim().is_empty() {
            c.error(
                IssueCode::EmptyIdentifier,
                &loc,
                "node instance id is empty",
            );
        }
        if nodes.contains_key(node.instance_id.as_str()) {
            c.error(
                IssueCode::DuplicateNodeId,
                &loc,
                format!(
                    "node instance id `{}` is used more than once",
                    node.instance_id
                ),
            );
        } else {
            nodes.insert(&node.instance_id, node);
        }
        if !comp.maps.contains_key(&node.map_id) {
            c.error(
                IssueCode::UnknownMap,
                &loc,
                format!("node references unknown map `{}`", node.map_id),
            );
        }
    }
    let used: BTreeSet<&str> = comp.nodes.iter().map(|n| n.map_id.as_str()).collect();
    for key in comp.maps.keys() {
        if !used.contains(key.as_str()) {
            c.warn(
                IssueCode::UnusedMap,
                format!("map {key}"),
                "map is not instantiated by any node",
            );
        }
    }
    let map_of = |id: &str| nodes.get(id).and_then(|n| comp.maps.get(&n.map_id));

    // ---- wires ----------------------------------------------------------
    let mut drivers: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (i, wire) in comp.wires.iter().enumerate() {
        let loc = format!("wire #{i} {}", wire.describe());
        if comp.wires[..i].contains(wire) {
            c.error(
                IssueCode::DuplicateWire,
                &loc,
                "wire is listed more than once",
            );
            continue;
        }
        if let Some(s) = wire.scale {
            if !s.is_finite() || s == 0.0 {
                c.error(
                    IssueCode::InvalidScale,
                    &loc,
                    format!("wire scale must be finite and non-zero, got {s}"),
                );
            }
        }
        if let Some(fb) = &wire.feedback {
            if fb.max_iterations == 0 {
                c.error(
                    IssueCode::InvalidFeedback,
                    &loc,
                    "feedback wire must allow at least one iteration",
                );
            }
        }
        let src = resolve_endpoint(
            &mut c,
            &loc,
            map_of(&wire.from_node),
            &wire.from_node,
            &wire.from_port,
            true,
        );
        let dst = resolve_endpoint(
            &mut c,
            &loc,
            map_of(&wire.to_node),
            &wire.to_node,
            &wire.to_port,
            false,
        );
        if dst.is_some() {
            *drivers
                .entry((wire.to_node.clone(), wire.to_port.clone()))
                .or_default() += 1;
        }
        let (Some(src), Some(dst)) = (src, dst) else {
            continue;
        };
        if !src.dimension.is_compatible(&dst.dimension) {
            c.error(
                IssueCode::DimensionMismatch,
                &loc,
                format!(
                    "dimension mismatch: `{}` [{}] -> `{}` [{}]",
                    src.symbol, src.dimension, dst.symbol, dst.dimension
                ),
            );
        }
        let scale = wire
            .scale
            .filter(|s| s.is_finite() && *s != 0.0)
            .unwrap_or(1.0);
        match domain::classify(&src.domain.scaled(scale), &dst.domain) {
            Ok(DomainCompat::GuaranteedSubset | DomainCompat::SymbolicMatch) => {}
            Ok(DomainCompat::Disjoint) => c.error(
                IssueCode::DomainDisjoint,
                &loc,
                format!(
                    "domains are disjoint: produced {} but consumer admits {}",
                    src.domain.scaled(scale),
                    dst.domain
                ),
            ),
            Ok(DomainCompat::PartialOverlap { .. }) => c.warn(
                IssueCode::DomainGuardRequired,
                &loc,
                format!(
                    "partial domain overlap: guard `{}` required",
                    dst.domain.guard_expr(&dst.symbol)
                ),
            ),
            Ok(DomainCompat::SymbolicUnknown) => c.warn(
                IssueCode::DomainSymbolicUnknown,
                &loc,
                format!(
                    "cannot decide symbolic domains {} -> {}",
                    src.domain, dst.domain
                ),
            ),
            // Malformed domains are reported once, at the map level.
            Err(_) => {}
        }
    }

    // ---- boundary -------------------------------------------------------
    let mut seen_bi = BTreeSet::new();
    for r in &comp.boundary_inputs {
        let loc = format!("boundary input {}.{}", r.node, r.port);
        match map_of(&r.node) {
            None => c.error(IssueCode::InvalidBoundaryRef, &loc, "unknown node"),
            Some(m) if m.input(&r.port).is_none() => c.error(
                IssueCode::InvalidBoundaryRef,
                &loc,
                "not an input port of the node's map",
            ),
            Some(_) => {
                if seen_bi.insert(r) {
                    *drivers.entry((r.node.clone(), r.port.clone())).or_default() += 1;
                } else {
                    c.error(
                        IssueCode::InvalidBoundaryRef,
                        &loc,
                        "exposed more than once",
                    );
                }
            }
        }
    }
    let mut seen_bo = BTreeSet::new();
    for r in &comp.boundary_outputs {
        let loc = format!("boundary output {}.{}", r.node, r.port);
        match map_of(&r.node) {
            None => c.error(IssueCode::InvalidBoundaryRef, &loc, "unknown node"),
            Some(m) if m.output(&r.port).is_none() => c.error(
                IssueCode::InvalidBoundaryRef,
                &loc,
                "not an output port of the node's map",
            ),
            Some(_) => {
                if !seen_bo.insert(r) {
                    c.error(
                        IssueCode::InvalidBoundaryRef,
                        &loc,
                        "exposed more than once",
                    );
                }
            }
        }
    }

    // ---- input coverage -------------------------------------------------
    for (id, node) in &nodes {
        let Some(map) = comp.maps.get(&node.map_id) else {
            continue;
        };
        for port in &map.inputs {
            let n = drivers
                .get(&((*id).to_string(), port.name.clone()))
                .copied()
                .unwrap_or(0);
            let loc = format!("input {id}.{}", port.name);
            if n == 0 && !port.optional {
                c.error(
                    IssueCode::MissingRequiredInput,
                    &loc,
                    "required input has no wire and is not a boundary input",
                );
            } else if n > 1 {
                c.error(
                    IssueCode::ConflictingInputDriver,
                    &loc,
                    format!("input is driven {n} times (wires + boundary)"),
                );
            }
        }
    }

    // ---- cycles ---------------------------------------------------------
    if let Err(stuck) = comp.topological_layers() {
        c.error(
            IssueCode::UndeclaredCycle,
            format!("nodes {}", stuck.join(", ")),
            "non-feedback wires form a cycle; mark the closing wire with `feedback` and an iteration bound",
        );
    }

    // ---- claims ---------------------------------------------------------
    let mut claim_ids = BTreeSet::new();
    for claim in &comp.claims {
        let loc = format!("claim {}", claim.id);
        if !claim_ids.insert(claim.id.as_str()) {
            c.error(
                IssueCode::DuplicateClaimId,
                &loc,
                "claim id is used more than once",
            );
        }
        if !is_lean_ident(&claim.id) {
            c.error(
                IssueCode::InvalidClaimId,
                &loc,
                "claim id must match [A-Za-z_][A-Za-z0-9_']*",
            );
        }
        if claim.statement_lean.trim().is_empty() {
            c.error(
                IssueCode::EmptyClaimStatement,
                &loc,
                "claim statement is empty",
            );
        }
        for a in &claim.required_assumptions {
            if !all_assumptions.contains(a) {
                c.error(
                    IssueCode::UnknownAssumption,
                    &loc,
                    format!("claim requires unknown assumption `{a}`"),
                );
            }
        }
    }

    let error_count = c
        .issues
        .iter()
        .filter(|i| i.severity == Severity::Error)
        .count();
    let warning_count = c.issues.len() - error_count;
    ValidationReport {
        composition_id: comp.id.clone(),
        composition_digest: comp.content_digest(),
        ok: error_count == 0,
        error_count,
        warning_count,
        issues: c.issues,
    }
}

fn resolve_endpoint<'a>(
    c: &mut Collector,
    loc: &str,
    map: Option<&'a LawMap>,
    node: &str,
    port: &str,
    is_source: bool,
) -> Option<&'a Port> {
    let Some(map) = map else {
        c.error(
            IssueCode::UnknownNode,
            loc,
            format!("wire references unknown node `{node}`"),
        );
        return None;
    };
    let (wanted, other, dir, other_dir) = if is_source {
        (map.output(port), map.input(port), "output", "input")
    } else {
        (map.input(port), map.output(port), "input", "output")
    };
    match (wanted, other) {
        (Some(p), _) => Some(p),
        (None, Some(_)) => {
            c.error(
                IssueCode::WrongPortDirection,
                loc,
                format!("`{node}.{port}` is an {other_dir}, expected an {dir}"),
            );
            None
        }
        (None, None) => {
            c.error(
                IssueCode::UnknownPort,
                loc,
                format!("map `{}` has no {dir} port `{port}`", map.id),
            );
            None
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn port(name: &str, dim: Dimension, domain: DomainBound) -> Port {
        Port {
            name: name.into(),
            symbol: name.into(),
            dimension: dim,
            domain,
            unit_label: String::new(),
            description: String::new(),
            optional: false,
        }
    }

    pub(crate) fn law(id: &str, inputs: Vec<Port>, outputs: Vec<Port>) -> LawMap {
        LawMap {
            id: id.into(),
            version: "1".into(),
            name: id.into(),
            inputs,
            outputs,
            assumptions: vec![],
            equation: String::new(),
            lean_expr: None,
            provenance: None,
            domain_tag: None,
        }
    }

    pub(crate) fn node(id: &str, map: &str) -> NodeInstance {
        NodeInstance {
            instance_id: id.into(),
            map_id: map.into(),
            label: id.into(),
        }
    }

    /// rigidity(E, I) -> D ; deflection(F, L, D) -> delta
    pub(crate) fn beam() -> Composition {
        let rig = law(
            "beam_rigidity",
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
        );
        let defl = law(
            "tip_deflection",
            vec![
                port("F", Dimension::force(), DomainBound::NonNegative),
                port("L", Dimension::length(), DomainBound::Positive),
                port("D", Dimension::flexural_rigidity(), DomainBound::Positive),
            ],
            vec![port("delta", Dimension::length(), DomainBound::NonNegative)],
        );
        Composition {
            id: "beam".into(),
            name: "beam".into(),
            nodes: vec![
                node("rigidity", "beam_rigidity"),
                node("deflection", "tip_deflection"),
            ],
            maps: [(rig.id.clone(), rig), (defl.id.clone(), defl)].into(),
            wires: vec![Wire::new("rigidity", "D", "deflection", "D")],
            boundary_inputs: vec![
                PortRef::new("rigidity", "E"),
                PortRef::new("rigidity", "I"),
                PortRef::new("deflection", "F"),
                PortRef::new("deflection", "L"),
            ],
            boundary_outputs: vec![PortRef::new("deflection", "delta")],
            claims: vec![],
            parent_ids: vec![],
        }
    }

    #[test]
    fn valid_beam_passes() {
        let r = validate_composition(&beam());
        assert!(r.ok, "{:#?}", r.issues);
        assert_eq!(r.error_count, 0);
        assert_eq!(r.warning_count, 0);
        assert_eq!(r.composition_digest, beam().content_digest());
    }

    #[test]
    fn digest_is_stable_and_sensitive() {
        let a = beam();
        let mut b = beam();
        assert_eq!(a.content_digest(), b.content_digest());
        b.name = "other".into();
        assert_ne!(a.content_digest(), b.content_digest());
    }

    #[test]
    fn detects_dimension_mismatch() {
        let mut comp = beam();
        comp.maps.get_mut("tip_deflection").unwrap().inputs[2].dimension = Dimension::force();
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::DimensionMismatch));
    }

    #[test]
    fn detects_wrong_direction_unknown_port_and_node() {
        let mut comp = beam();
        comp.wires
            .push(Wire::new("deflection", "F", "rigidity", "E"));
        comp.wires
            .push(Wire::new("rigidity", "nope", "deflection", "L"));
        comp.wires.push(Wire::new("ghost", "D", "deflection", "D"));
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::WrongPortDirection));
        assert!(r.has_error(IssueCode::UnknownPort));
        assert!(r.has_error(IssueCode::UnknownNode));
    }

    #[test]
    fn detects_missing_and_conflicting_inputs() {
        let mut comp = beam();
        comp.boundary_inputs.retain(|r| r.port != "L");
        comp.boundary_inputs.push(PortRef::new("deflection", "D"));
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::MissingRequiredInput));
        assert!(r.has_error(IssueCode::ConflictingInputDriver));
    }

    #[test]
    fn optional_inputs_may_be_unwired() {
        let mut comp = beam();
        comp.boundary_inputs.retain(|r| r.port != "L");
        comp.maps.get_mut("tip_deflection").unwrap().inputs[1].optional = true;
        assert!(validate_composition(&comp).ok);
    }

    #[test]
    fn detects_cycles_but_accepts_declared_feedback() {
        let mut comp = beam();
        // deflection.delta -> rigidity.I closes a loop (dimension mismatch too).
        comp.boundary_inputs.retain(|r| r.port != "I");
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[1].dimension = Dimension::length();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[1].domain = DomainBound::NonNegative;
        comp.wires
            .push(Wire::new("deflection", "delta", "rigidity", "I"));
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::UndeclaredCycle), "{:#?}", r.issues);

        comp.wires[1].feedback = Some(FeedbackSpec { max_iterations: 20 });
        let r = validate_composition(&comp);
        assert!(!r.has(IssueCode::UndeclaredCycle));
        assert!(r.ok, "{:#?}", r.issues);

        comp.wires[1].feedback = Some(FeedbackSpec { max_iterations: 0 });
        assert!(validate_composition(&comp).has_error(IssueCode::InvalidFeedback));
    }

    #[test]
    fn detects_domain_disjoint_and_guard() {
        let mut comp = beam();
        comp.maps.get_mut("tip_deflection").unwrap().inputs[2].domain =
            DomainBound::interval(None, Some(0.0), false, true);
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::DomainDisjoint));

        let mut comp = beam();
        comp.maps.get_mut("tip_deflection").unwrap().inputs[2].domain =
            DomainBound::closed(1.0, 1e9);
        let r = validate_composition(&comp);
        assert!(r.ok);
        let w = r
            .issues
            .iter()
            .find(|i| i.code == IssueCode::DomainGuardRequired)
            .unwrap();
        assert!(w.message.contains("1 <= D <= 1000000000"), "{}", w.message);
    }

    #[test]
    fn detects_invalid_domains_scales_and_duplicates() {
        let mut comp = beam();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[0].domain =
            DomainBound::interval(Some(f64::NAN), None, true, true);
        comp.maps.get_mut("beam_rigidity").unwrap().outputs[0].domain =
            DomainBound::closed(5.0, 1.0);
        comp.wires[0].scale = Some(0.0);
        comp.nodes.push(node("rigidity", "beam_rigidity"));
        comp.wires.push(comp.wires[0].clone());
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::InvalidDomain));
        assert!(r.has_error(IssueCode::InvalidScale));
        assert!(r.has_error(IssueCode::DuplicateNodeId));
        assert!(r.has_error(IssueCode::DuplicateWire));
        assert_eq!(
            r.issues
                .iter()
                .filter(|i| i.code == IssueCode::InvalidDomain)
                .count(),
            2
        );
    }

    #[test]
    fn scaled_wire_domains_are_checked() {
        let mut comp = beam();
        // D in (0, ∞) scaled by -1 lands in (-∞, 0): disjoint with (0, ∞).
        comp.wires[0].scale = Some(-1.0);
        assert!(validate_composition(&comp).has_error(IssueCode::DomainDisjoint));
    }

    #[test]
    fn claims_are_checked() {
        let mut comp = beam();
        comp.maps
            .get_mut("beam_rigidity")
            .unwrap()
            .assumptions
            .push(Assumption {
                id: "linear_elastic".into(),
                expression: "small strain".into(),
                description: String::new(),
            });
        let claim = Claim {
            id: "rigidity_pos".into(),
            name: "D > 0".into(),
            statement_lean: "True".into(),
            description: String::new(),
            required_assumptions: vec![
                "linear_elastic".into(),
                "beam_rigidity::linear_elastic".into(),
            ],
            proof_lean: None,
        };
        comp.claims.push(claim.clone());
        assert!(validate_composition(&comp).ok);
        let mut bad = claim;
        bad.id = "bad id".into();
        bad.statement_lean = " ".into();
        bad.required_assumptions = vec!["nonexistent".into()];
        comp.claims.push(bad);
        comp.claims.push(comp.claims[0].clone());
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::InvalidClaimId));
        assert!(r.has_error(IssueCode::EmptyClaimStatement));
        assert!(r.has_error(IssueCode::UnknownAssumption));
        assert!(r.has_error(IssueCode::DuplicateClaimId));
    }

    #[test]
    fn map_table_problems() {
        let mut comp = beam();
        let m = comp.maps.remove("tip_deflection").unwrap();
        comp.maps.insert("renamed".into(), m);
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::MapKeyMismatch));
        assert!(r.has_error(IssueCode::UnknownMap));
        assert!(r.has(IssueCode::UnusedMap));
        let mut comp = beam();
        let p = comp.maps["beam_rigidity"].inputs[0].clone();
        comp.maps.get_mut("beam_rigidity").unwrap().outputs.push(p);
        assert!(validate_composition(&comp).has_error(IssueCode::DuplicatePortName));
        let empty = Composition {
            nodes: vec![],
            wires: vec![],
            boundary_inputs: vec![],
            boundary_outputs: vec![],
            ..beam()
        };
        assert!(validate_composition(&empty).has_error(IssueCode::EmptyComposition));
    }

    #[test]
    fn layers_are_longest_path() {
        let layers = beam().topological_layers().unwrap();
        assert_eq!(
            layers,
            vec![vec!["rigidity".to_string()], vec!["deflection".to_string()]]
        );
    }

    #[test]
    fn serde_rejects_unknown_fields() {
        let json = serde_json::to_string(&beam()).unwrap();
        let back: Composition = serde_json::from_str(&json).unwrap();
        assert_eq!(back, beam());
        let tampered = json.replacen("\"wires\"", "\"wirez\"", 1);
        assert!(serde_json::from_str::<Composition>(&tampered).is_err());
    }

    #[test]
    fn lean_identifiers() {
        assert!(is_lean_ident("stiffness_ratio_ge_one"));
        assert!(is_lean_ident("h'"));
        assert!(!is_lean_ident("1abc"));
        assert!(!is_lean_ident("a-b"));
        assert!(!is_lean_ident(""));
    }
    #[test]
    fn standalone_law_maps_get_the_composition_checks_and_more() {
        let comp = beam();
        for map in comp.maps.values() {
            assert_eq!(validate_law_map(map), vec![], "{}", map.id);
        }
        let mut m = comp.maps["beam_rigidity"].clone();
        m.name = " ".into();
        m.outputs.clear();
        let dup = m.inputs[0].clone();
        m.inputs.push(dup);
        m.inputs[0].domain = DomainBound::interval(Some(f64::NAN), None, true, true);
        let ass = Assumption {
            id: "a".into(),
            expression: "x > 0".into(),
            description: String::new(),
        };
        m.assumptions = vec![ass.clone(), ass];
        let codes: Vec<IssueCode> = validate_law_map(&m).iter().map(|i| i.code).collect();
        assert_eq!(
            codes,
            vec![
                IssueCode::InvalidDomain,
                IssueCode::DuplicatePortName,
                IssueCode::DuplicateAssumptionId,
                IssueCode::EmptyIdentifier,
                IssueCode::MissingOutput,
            ]
        );
        assert!(
            validate_law_map(&m)
                .iter()
                .all(|i| i.severity == Severity::Error)
        );
        // Inside a composition the same map reports the shared checks only.
        let mut comp = comp;
        comp.maps.insert(m.id.clone(), m);
        let r = validate_composition(&comp);
        assert!(r.has_error(IssueCode::DuplicateAssumptionId));
        assert!(!r.has(IssueCode::MissingOutput));
    }
}
