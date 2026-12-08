//! Structural mutations of compositions and exact parent/child diffs.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::domain::DomainBound;
use crate::error::CoreError;
use crate::graph::{Claim, Composition, LawMap, NodeInstance, PortRef, Wire};

/// A single structural edit.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum MutationOp {
    /// Adds a node instance (and its map, if not already present).
    AddNode {
        /// New node.
        node: NodeInstance,
        /// Its law map.
        map: LawMap,
    },
    /// Removes a node, every wire touching it and its boundary exposures.
    RemoveNode {
        /// Node to remove.
        instance_id: String,
    },
    /// Points an existing node at a different law map.
    ReplaceMap {
        /// Node whose map changes.
        instance_id: String,
        /// Replacement map.
        new_map: LawMap,
    },
    /// Removes one wire (optional) and adds another.
    Rewire {
        /// Wire to remove; must exist when given.
        #[serde(default)]
        remove: Option<Wire>,
        /// Wire to add; must not already exist.
        add: Wire,
    },
    /// Inserts a node into an existing wire: `a -> b` becomes `a -> n.in_port`, `n.out_port -> b`.
    SpliceNode {
        /// Wire to split.
        existing_wire: Wire,
        /// Node to insert.
        node: NodeInstance,
        /// Its law map.
        map: LawMap,
        /// Input port of the inserted node fed by the original producer.
        in_port: String,
        /// Output port of the inserted node feeding the original consumer.
        out_port: String,
    },
    /// Changes the admissible domain of a map port.
    UpdateDomain {
        /// Map to edit.
        map_id: String,
        /// Port to edit (input or output).
        port_name: String,
        /// New domain.
        new_domain: DomainBound,
    },
    /// Adds a formal claim.
    AddClaim(Claim),
    /// Exposes a node input as a composition boundary input.
    ExposeInput(PortRef),
    /// Exposes a node output as a composition boundary output.
    ExposeOutput(PortRef),
}

impl MutationOp {
    /// Short operation name.
    pub fn name(&self) -> &'static str {
        match self {
            Self::AddNode { .. } => "add_node",
            Self::RemoveNode { .. } => "remove_node",
            Self::ReplaceMap { .. } => "replace_map",
            Self::Rewire { .. } => "rewire",
            Self::SpliceNode { .. } => "splice_node",
            Self::UpdateDomain { .. } => "update_domain",
            Self::AddClaim(_) => "add_claim",
            Self::ExposeInput(_) => "expose_input",
            Self::ExposeOutput(_) => "expose_output",
        }
    }
}

/// A named sequence of mutations producing a child composition from one or
/// more parents (parents are merged by disjoint union first).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MutationPlan {
    /// Id of the resulting composition.
    pub child_id: String,
    /// Name of the resulting composition.
    pub child_name: String,
    /// Free-text description.
    #[serde(default)]
    pub description: String,
    /// Operations, applied in order.
    pub ops: Vec<MutationOp>,
}

/// A node whose law map changed between parent and child.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MapReplacement {
    /// Node instance.
    pub instance_id: String,
    /// Map id before.
    pub before_map: String,
    /// Map id after.
    pub after_map: String,
    /// Map digest before.
    pub before_digest: String,
    /// Map digest after.
    pub after_digest: String,
}

/// A port domain that changed.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DomainChange {
    /// Map id.
    pub map_id: String,
    /// Port name.
    pub port_name: String,
    /// Domain before.
    pub before: DomainBound,
    /// Domain after.
    pub after: DomainBound,
}

/// Whether a wire appeared or disappeared.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WireChangeKind {
    /// Present only in the child.
    Added,
    /// Present only in the parent.
    Removed,
}

/// A wire-level change.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct WireChange {
    /// Added or removed.
    pub change: WireChangeKind,
    /// The wire.
    pub wire: Wire,
}

/// Exact structural difference between a parent (or merged parents) and a child.
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct MutationDiff {
    /// Content digests of the parent compositions.
    pub parent_digests: Vec<String>,
    /// Content digest of the child.
    pub child_digest: String,
    /// Map ids present in both with identical content.
    pub preserved_maps: Vec<String>,
    /// Map ids only in the child.
    pub added_maps: Vec<String>,
    /// Map ids only in the parent.
    pub removed_maps: Vec<String>,
    /// Nodes whose map id or map content changed.
    pub replaced_maps: Vec<MapReplacement>,
    /// `map::assumption` keys with identical expressions in both.
    pub preserved_assumptions: Vec<String>,
    /// `map::assumption` keys new (or with a changed expression) in the child.
    pub new_assumptions: Vec<String>,
    /// `map::assumption` keys dropped (or with a changed expression) from the parent.
    pub removed_assumptions: Vec<String>,
    /// Port domain changes for maps present in both.
    pub domain_changes: Vec<DomainChange>,
    /// Wires added or removed.
    pub wire_changes: Vec<WireChange>,
    /// Node ids only in the child.
    pub added_nodes: Vec<String>,
    /// Node ids only in the parent.
    pub removed_nodes: Vec<String>,
    /// Claim ids only in the child.
    pub added_claims: Vec<String>,
    /// Claim ids only in the parent.
    pub removed_claims: Vec<String>,
}

/// Rendering status of a node relative to a diff.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NodeStatus {
    /// Unchanged from the parent.
    Preserved,
    /// New in the child.
    Added,
    /// Same node, different map or domains.
    Modified,
}

impl MutationDiff {
    /// Status of `instance_id` (whose map is `map_id`) in the child.
    pub fn node_status(&self, instance_id: &str, map_id: &str) -> NodeStatus {
        if self.added_nodes.iter().any(|n| n == instance_id) {
            NodeStatus::Added
        } else if self
            .replaced_maps
            .iter()
            .any(|r| r.instance_id == instance_id)
            || self.domain_changes.iter().any(|d| d.map_id == map_id)
        {
            NodeStatus::Modified
        } else {
            NodeStatus::Preserved
        }
    }

    /// Whether `wire` was added by the mutation.
    pub fn wire_added(&self, wire: &Wire) -> bool {
        self.wire_changes
            .iter()
            .any(|c| c.change == WireChangeKind::Added && &c.wire == wire)
    }
}

fn err(msg: impl Into<String>) -> CoreError {
    CoreError::Mutation(msg.into())
}

fn insert_map(comp: &mut Composition, map: &LawMap) -> Result<(), CoreError> {
    match comp.maps.get(&map.id) {
        Some(existing) if existing != map => Err(err(format!(
            "map `{}` already exists with different content; give the new map a new id",
            map.id
        ))),
        Some(_) => Ok(()),
        None => {
            comp.maps.insert(map.id.clone(), map.clone());
            Ok(())
        }
    }
}

fn add_node(comp: &mut Composition, node: &NodeInstance, map: &LawMap) -> Result<(), CoreError> {
    if comp.node(&node.instance_id).is_some() {
        return Err(err(format!("node `{}` already exists", node.instance_id)));
    }
    if node.map_id != map.id {
        return Err(err(format!(
            "node `{}` references map `{}` but the supplied map is `{}`",
            node.instance_id, node.map_id, map.id
        )));
    }
    insert_map(comp, map)?;
    comp.nodes.push(node.clone());
    Ok(())
}

fn gc_maps(comp: &mut Composition) {
    let used: BTreeSet<String> = comp.nodes.iter().map(|n| n.map_id.clone()).collect();
    comp.maps.retain(|k, _| used.contains(k));
}

fn require_node(comp: &Composition, id: &str) -> Result<(), CoreError> {
    if comp.node(id).is_none() {
        return Err(err(format!("unknown node `{id}`")));
    }
    Ok(())
}

/// Applies `op` in place. Structural preconditions (existing nodes, wires,
/// map-id consistency) are enforced here; typing is left to the validator.
fn apply_in_place(comp: &mut Composition, op: &MutationOp) -> Result<(), CoreError> {
    match op {
        MutationOp::AddNode { node, map } => add_node(comp, node, map),
        MutationOp::RemoveNode { instance_id } => {
            require_node(comp, instance_id)?;
            comp.nodes.retain(|n| &n.instance_id != instance_id);
            comp.wires
                .retain(|w| &w.from_node != instance_id && &w.to_node != instance_id);
            comp.boundary_inputs.retain(|r| &r.node != instance_id);
            comp.boundary_outputs.retain(|r| &r.node != instance_id);
            gc_maps(comp);
            Ok(())
        }
        MutationOp::ReplaceMap {
            instance_id,
            new_map,
        } => {
            require_node(comp, instance_id)?;
            let old = comp
                .node(instance_id)
                .map(|n| n.map_id.clone())
                .unwrap_or_default();
            if old == new_map.id {
                // Same id, new content: replace in place only if this is the sole user.
                let users = comp.nodes.iter().filter(|n| n.map_id == old).count();
                if users > 1 {
                    return Err(err(format!(
                        "map `{old}` is shared by {users} nodes; replace it under a new id"
                    )));
                }
                comp.maps.insert(new_map.id.clone(), new_map.clone());
            } else {
                insert_map(comp, new_map)?;
                for n in comp
                    .nodes
                    .iter_mut()
                    .filter(|n| &n.instance_id == instance_id)
                {
                    n.map_id = new_map.id.clone();
                }
                gc_maps(comp);
            }
            Ok(())
        }
        MutationOp::Rewire { remove, add } => {
            if let Some(r) = remove {
                let before = comp.wires.len();
                comp.wires.retain(|w| w != r);
                if comp.wires.len() == before {
                    return Err(err(format!("wire {} does not exist", r.describe())));
                }
            }
            if comp.wires.contains(add) {
                return Err(err(format!("wire {} already exists", add.describe())));
            }
            require_node(comp, &add.from_node)?;
            require_node(comp, &add.to_node)?;
            // A wired input can no longer also be a boundary input.
            comp.boundary_inputs
                .retain(|r| !(r.node == add.to_node && r.port == add.to_port));
            comp.wires.push(add.clone());
            Ok(())
        }
        MutationOp::SpliceNode {
            existing_wire,
            node,
            map,
            in_port,
            out_port,
        } => {
            let Some(idx) = comp.wires.iter().position(|w| w == existing_wire) else {
                return Err(err(format!(
                    "wire {} does not exist",
                    existing_wire.describe()
                )));
            };
            if map.input(in_port).is_none() {
                return Err(err(format!("map `{}` has no input `{in_port}`", map.id)));
            }
            if map.output(out_port).is_none() {
                return Err(err(format!("map `{}` has no output `{out_port}`", map.id)));
            }
            add_node(comp, node, map)?;
            let first = Wire {
                from_node: existing_wire.from_node.clone(),
                from_port: existing_wire.from_port.clone(),
                to_node: node.instance_id.clone(),
                to_port: in_port.clone(),
                scale: existing_wire.scale,
                feedback: None,
            };
            let second = Wire {
                from_node: node.instance_id.clone(),
                from_port: out_port.clone(),
                to_node: existing_wire.to_node.clone(),
                to_port: existing_wire.to_port.clone(),
                scale: None,
                feedback: existing_wire.feedback.clone(),
            };
            comp.wires.splice(idx..=idx, [first, second]);
            Ok(())
        }
        MutationOp::UpdateDomain {
            map_id,
            port_name,
            new_domain,
        } => {
            let map = comp
                .maps
                .get_mut(map_id)
                .ok_or_else(|| err(format!("unknown map `{map_id}`")))?;
            let port = map
                .port_mut(port_name)
                .ok_or_else(|| err(format!("map `{map_id}` has no port `{port_name}`")))?;
            port.domain = new_domain.clone();
            Ok(())
        }
        MutationOp::AddClaim(claim) => {
            if comp.claims.iter().any(|c| c.id == claim.id) {
                return Err(err(format!("claim `{}` already exists", claim.id)));
            }
            comp.claims.push(claim.clone());
            Ok(())
        }
        MutationOp::ExposeInput(r) => {
            require_node(comp, &r.node)?;
            if comp.boundary_inputs.contains(r) {
                return Err(err(format!("{}.{} is already exposed", r.node, r.port)));
            }
            comp.boundary_inputs.push(r.clone());
            Ok(())
        }
        MutationOp::ExposeOutput(r) => {
            require_node(comp, &r.node)?;
            if comp.boundary_outputs.contains(r) {
                return Err(err(format!("{}.{} is already exposed", r.node, r.port)));
            }
            comp.boundary_outputs.push(r.clone());
            Ok(())
        }
    }
}

/// Applies a single mutation, returning the child and its exact diff.
///
/// The child keeps the parent's id, name and lineage; use [`apply_plan`] to
/// produce a named child with recorded parents.
pub fn apply_mutation(
    parent: &Composition,
    op: &MutationOp,
) -> Result<(Composition, MutationDiff), CoreError> {
    let mut child = parent.clone();
    apply_in_place(&mut child, op)?;
    let diff = diff_compositions(parent, &child, vec![parent.content_digest()]);
    Ok((child, diff))
}

/// Disjoint union of several parents (shared maps must be identical).
pub fn merge_compositions(parents: &[&Composition]) -> Result<Composition, CoreError> {
    let Some((first, rest)) = parents.split_first() else {
        return Err(err("at least one parent composition is required"));
    };
    let mut merged = (*first).clone();
    for p in rest {
        for map in p.maps.values() {
            insert_map(&mut merged, map)?;
        }
        for n in &p.nodes {
            if merged.node(&n.instance_id).is_some() {
                return Err(err(format!(
                    "node id `{}` occurs in more than one parent; rename before merging",
                    n.instance_id
                )));
            }
            merged.nodes.push(n.clone());
        }
        for w in &p.wires {
            if !merged.wires.contains(w) {
                merged.wires.push(w.clone());
            }
        }
        for r in &p.boundary_inputs {
            if !merged.boundary_inputs.contains(r) {
                merged.boundary_inputs.push(r.clone());
            }
        }
        for r in &p.boundary_outputs {
            if !merged.boundary_outputs.contains(r) {
                merged.boundary_outputs.push(r.clone());
            }
        }
        for c in &p.claims {
            match merged.claims.iter().find(|x| x.id == c.id) {
                Some(x) if x != c => {
                    return Err(err(format!("claim `{}` differs between parents", c.id)));
                }
                Some(_) => {}
                None => merged.claims.push(c.clone()),
            }
        }
    }
    Ok(merged)
}

/// Merges `parents`, applies the plan's ops in order and names the child.
/// The diff is taken against the merged parents and records every parent digest.
pub fn apply_plan(
    parents: &[&Composition],
    plan: &MutationPlan,
) -> Result<(Composition, MutationDiff), CoreError> {
    if plan.child_id.trim().is_empty() {
        return Err(err("plan child_id is empty"));
    }
    let base = merge_compositions(parents)?;
    let mut child = base.clone();
    for (i, op) in plan.ops.iter().enumerate() {
        apply_in_place(&mut child, op).map_err(|e| err(format!("op #{i} ({}): {e}", op.name())))?;
    }
    child.id = plan.child_id.clone();
    child.name = plan.child_name.clone();
    child.parent_ids = parents.iter().map(|p| p.id.clone()).collect();
    let digests = parents.iter().map(|p| p.content_digest()).collect();
    let diff = diff_compositions(&base, &child, digests);
    Ok((child, diff))
}

fn assumption_index(comp: &Composition) -> BTreeMap<String, String> {
    comp.maps
        .values()
        .flat_map(|m| {
            m.assumptions
                .iter()
                .map(move |a| (format!("{}::{}", m.id, a.id), a.expression.clone()))
        })
        .collect()
}

/// Computes the exact structural diff `before → after`.
pub fn diff_compositions(
    before: &Composition,
    after: &Composition,
    parent_digests: Vec<String>,
) -> MutationDiff {
    let mut d = MutationDiff {
        parent_digests,
        child_digest: after.content_digest(),
        ..MutationDiff::default()
    };

    for (id, m) in &before.maps {
        match after.maps.get(id) {
            Some(n) if n == m => d.preserved_maps.push(id.clone()),
            Some(n) => {
                for p in m.inputs.iter().chain(&m.outputs) {
                    if let Some(q) = n.port(&p.name) {
                        if q.domain != p.domain {
                            d.domain_changes.push(DomainChange {
                                map_id: id.clone(),
                                port_name: p.name.clone(),
                                before: p.domain.clone(),
                                after: q.domain.clone(),
                            });
                        }
                    }
                }
            }
            None => d.removed_maps.push(id.clone()),
        }
    }
    d.added_maps = after
        .maps
        .keys()
        .filter(|k| !before.maps.contains_key(*k))
        .cloned()
        .collect();

    for n in &before.nodes {
        let Some(m) = after.node(&n.instance_id) else {
            d.removed_nodes.push(n.instance_id.clone());
            continue;
        };
        let digest_of = |c: &Composition, id: &str| {
            c.maps
                .get(id)
                .map(LawMap::content_digest)
                .unwrap_or_default()
        };
        let (bd, ad) = (digest_of(before, &n.map_id), digest_of(after, &m.map_id));
        let only_domains = n.map_id == m.map_id
            && d.domain_changes.iter().any(|c| c.map_id == n.map_id)
            && same_except_domains(before.maps.get(&n.map_id), after.maps.get(&m.map_id));
        if (n.map_id != m.map_id || bd != ad) && !only_domains {
            d.replaced_maps.push(MapReplacement {
                instance_id: n.instance_id.clone(),
                before_map: n.map_id.clone(),
                after_map: m.map_id.clone(),
                before_digest: bd,
                after_digest: ad,
            });
        }
    }
    d.added_nodes = after
        .nodes
        .iter()
        .filter(|n| before.node(&n.instance_id).is_none())
        .map(|n| n.instance_id.clone())
        .collect();

    let (ba, aa) = (assumption_index(before), assumption_index(after));
    for (k, e) in &ba {
        match aa.get(k) {
            Some(f) if f == e => d.preserved_assumptions.push(k.clone()),
            _ => d.removed_assumptions.push(k.clone()),
        }
    }
    for (k, e) in &aa {
        if ba.get(k) != Some(e) {
            d.new_assumptions.push(k.clone());
        }
    }

    for w in &before.wires {
        if !after.wires.contains(w) {
            d.wire_changes.push(WireChange {
                change: WireChangeKind::Removed,
                wire: w.clone(),
            });
        }
    }
    for w in &after.wires {
        if !before.wires.contains(w) {
            d.wire_changes.push(WireChange {
                change: WireChangeKind::Added,
                wire: w.clone(),
            });
        }
    }

    let bc: BTreeSet<&str> = before.claims.iter().map(|c| c.id.as_str()).collect();
    let ac: BTreeSet<&str> = after.claims.iter().map(|c| c.id.as_str()).collect();
    d.added_claims = ac.difference(&bc).map(|s| s.to_string()).collect();
    d.removed_claims = bc.difference(&ac).map(|s| s.to_string()).collect();
    d
}

/// True when two maps differ only in port domains.
fn same_except_domains(a: Option<&LawMap>, b: Option<&LawMap>) -> bool {
    let (Some(a), Some(b)) = (a, b) else {
        return false;
    };
    let mut a = a.clone();
    for p in a.inputs.iter_mut().chain(a.outputs.iter_mut()) {
        if let Some(q) = b.port(&p.name) {
            p.domain = q.domain.clone();
        }
    }
    &a == b
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dimension::Dimension;
    use crate::graph::tests::{beam, law, node, port};
    use crate::graph::{Assumption, IssueCode, validate_composition};

    fn stiffening_map() -> LawMap {
        let mut m = law(
            "thermal_stiffening",
            vec![
                port("D0", Dimension::flexural_rigidity(), DomainBound::Positive),
                port(
                    "k",
                    Dimension::dimensionless(),
                    DomainBound::closed(0.0, 50.0),
                ),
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
        );
        m.assumptions.push(Assumption {
            id: "stiffening_nonneg".into(),
            expression: "k >= 0".into(),
            description: String::new(),
        });
        m
    }

    fn splice() -> MutationOp {
        MutationOp::SpliceNode {
            existing_wire: Wire::new("rigidity", "D", "deflection", "D"),
            node: node("stiffening", "thermal_stiffening"),
            map: stiffening_map(),
            in_port: "D0".into(),
            out_port: "D_eff".into(),
        }
    }

    #[test]
    fn splice_node_rewires_and_reports_diff() {
        let parent = beam();
        let (child, diff) = apply_mutation(&parent, &splice()).unwrap();
        assert_eq!(child.wires.len(), 2);
        assert_eq!(
            child.wires[0],
            Wire::new("rigidity", "D", "stiffening", "D0")
        );
        assert_eq!(
            child.wires[1],
            Wire::new("stiffening", "D_eff", "deflection", "D")
        );
        assert_eq!(diff.parent_digests, vec![parent.content_digest()]);
        assert_eq!(diff.child_digest, child.content_digest());
        assert_eq!(diff.added_maps, vec!["thermal_stiffening".to_string()]);
        assert_eq!(diff.added_nodes, vec!["stiffening".to_string()]);
        assert_eq!(
            diff.preserved_maps,
            vec!["beam_rigidity".to_string(), "tip_deflection".to_string()]
        );
        assert!(diff.removed_maps.is_empty() && diff.replaced_maps.is_empty());
        assert_eq!(
            diff.new_assumptions,
            vec!["thermal_stiffening::stiffening_nonneg".to_string()]
        );
        assert_eq!(diff.wire_changes.len(), 3);
        assert_eq!(
            diff.wire_changes
                .iter()
                .filter(|c| c.change == WireChangeKind::Removed)
                .count(),
            1
        );
        // k and eps_th are not wired yet.
        let r = validate_composition(&child);
        assert!(r.has_error(IssueCode::MissingRequiredInput));
        let (child, _) = apply_mutation(
            &child,
            &MutationOp::ExposeInput(PortRef::new("stiffening", "k")),
        )
        .unwrap();
        let (child, _) = apply_mutation(
            &child,
            &MutationOp::ExposeInput(PortRef::new("stiffening", "eps_th")),
        )
        .unwrap();
        assert!(validate_composition(&child).ok);
    }

    #[test]
    fn add_and_remove_node() {
        let parent = beam();
        let extra = law(
            "doubler",
            vec![port("x", Dimension::length(), DomainBound::NonNegative)],
            vec![port("y", Dimension::length(), DomainBound::NonNegative)],
        );
        let op = MutationOp::AddNode {
            node: node("dbl", "doubler"),
            map: extra.clone(),
        };
        let (child, diff) = apply_mutation(&parent, &op).unwrap();
        assert_eq!(diff.added_nodes, vec!["dbl".to_string()]);
        assert_eq!(diff.added_maps, vec!["doubler".to_string()]);
        assert!(apply_mutation(&child, &op).is_err(), "duplicate node id");

        let (child2, diff2) = apply_mutation(
            &child,
            &MutationOp::Rewire {
                remove: None,
                add: Wire::new("deflection", "delta", "dbl", "x"),
            },
        )
        .unwrap();
        assert_eq!(diff2.wire_changes.len(), 1);
        assert!(validate_composition(&child2).ok);

        let (child3, diff3) = apply_mutation(
            &child2,
            &MutationOp::RemoveNode {
                instance_id: "deflection".into(),
            },
        )
        .unwrap();
        assert_eq!(diff3.removed_nodes, vec!["deflection".to_string()]);
        assert_eq!(diff3.removed_maps, vec!["tip_deflection".to_string()]);
        assert!(child3.wires.is_empty());
        assert!(
            child3
                .boundary_inputs
                .iter()
                .all(|r| r.node != "deflection")
        );
        assert!(
            apply_mutation(
                &child3,
                &MutationOp::RemoveNode {
                    instance_id: "nope".into()
                }
            )
            .is_err()
        );
    }

    #[test]
    fn replace_map_reports_replacement() {
        let parent = beam();
        let mut v2 = parent.maps["beam_rigidity"].clone();
        v2.id = "beam_rigidity_v2".into();
        v2.version = "2".into();
        v2.equation = "D = E * I * c".into();
        let (child, diff) = apply_mutation(
            &parent,
            &MutationOp::ReplaceMap {
                instance_id: "rigidity".into(),
                new_map: v2,
            },
        )
        .unwrap();
        assert_eq!(child.node("rigidity").unwrap().map_id, "beam_rigidity_v2");
        assert_eq!(diff.replaced_maps.len(), 1);
        assert_eq!(diff.replaced_maps[0].before_map, "beam_rigidity");
        assert_eq!(diff.replaced_maps[0].after_map, "beam_rigidity_v2");
        assert_eq!(diff.added_maps, vec!["beam_rigidity_v2".to_string()]);
        assert_eq!(diff.removed_maps, vec!["beam_rigidity".to_string()]);
        assert_eq!(diff.preserved_maps, vec!["tip_deflection".to_string()]);

        // Same id, new content.
        let mut same = parent.maps["beam_rigidity"].clone();
        same.equation = "D = E I".into();
        let (_, diff) = apply_mutation(
            &parent,
            &MutationOp::ReplaceMap {
                instance_id: "rigidity".into(),
                new_map: same,
            },
        )
        .unwrap();
        assert_eq!(diff.replaced_maps.len(), 1);
        assert_ne!(
            diff.replaced_maps[0].before_digest,
            diff.replaced_maps[0].after_digest
        );
        assert!(diff.added_maps.is_empty() && diff.removed_maps.is_empty());
    }

    #[test]
    fn rewire_requires_existing_wire() {
        let parent = beam();
        let bogus = Wire::new("x", "y", "z", "w");
        assert!(
            apply_mutation(
                &parent,
                &MutationOp::Rewire {
                    remove: Some(bogus),
                    add: Wire::new("rigidity", "D", "deflection", "D"),
                }
            )
            .is_err()
        );
        // Adding a duplicate wire is rejected.
        assert!(
            apply_mutation(
                &parent,
                &MutationOp::Rewire {
                    remove: None,
                    add: Wire::new("rigidity", "D", "deflection", "D"),
                }
            )
            .is_err()
        );
        // Replacing the wire with a scaled one.
        let mut scaled = Wire::new("rigidity", "D", "deflection", "D");
        scaled.scale = Some(2.0);
        let (child, diff) = apply_mutation(
            &parent,
            &MutationOp::Rewire {
                remove: Some(Wire::new("rigidity", "D", "deflection", "D")),
                add: scaled.clone(),
            },
        )
        .unwrap();
        assert_eq!(child.wires, vec![scaled]);
        assert_eq!(diff.wire_changes.len(), 2);
    }

    #[test]
    fn update_domain_is_a_domain_change_not_a_replacement() {
        let parent = beam();
        let (child, diff) = apply_mutation(
            &parent,
            &MutationOp::UpdateDomain {
                map_id: "tip_deflection".into(),
                port_name: "L".into(),
                new_domain: DomainBound::closed(0.1, 10.0),
            },
        )
        .unwrap();
        assert_eq!(diff.domain_changes.len(), 1);
        assert_eq!(diff.domain_changes[0].port_name, "L");
        assert_eq!(diff.domain_changes[0].before, DomainBound::Positive);
        assert!(diff.replaced_maps.is_empty());
        assert_eq!(diff.preserved_maps, vec!["beam_rigidity".to_string()]);
        assert_eq!(
            diff.node_status("deflection", "tip_deflection"),
            NodeStatus::Modified
        );
        assert_eq!(
            diff.node_status("rigidity", "beam_rigidity"),
            NodeStatus::Preserved
        );
        assert!(validate_composition(&child).ok);
        assert!(
            apply_mutation(
                &parent,
                &MutationOp::UpdateDomain {
                    map_id: "tip_deflection".into(),
                    port_name: "nope".into(),
                    new_domain: DomainBound::Real,
                }
            )
            .is_err()
        );
    }

    #[test]
    fn add_claim_and_expose_output() {
        let parent = beam();
        let claim = Claim {
            id: "rigidity_pos".into(),
            name: "D > 0".into(),
            statement_lean: "True".into(),
            description: String::new(),
            required_assumptions: vec![],
            proof_lean: Some("trivial".into()),
        };
        let (child, diff) = apply_mutation(&parent, &MutationOp::AddClaim(claim.clone())).unwrap();
        assert_eq!(diff.added_claims, vec!["rigidity_pos".to_string()]);
        assert!(apply_mutation(&child, &MutationOp::AddClaim(claim)).is_err());
        let (c2, _) = apply_mutation(
            &child,
            &MutationOp::ExposeOutput(PortRef::new("rigidity", "D")),
        )
        .unwrap();
        assert_eq!(c2.boundary_outputs.len(), 2);
        assert!(
            apply_mutation(
                &c2,
                &MutationOp::ExposeOutput(PortRef::new("rigidity", "D"))
            )
            .is_err()
        );
    }

    #[test]
    fn plan_merges_parents_and_records_lineage() {
        let beam = beam();
        let thermal = {
            let m = law(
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
            );
            Composition {
                id: "thermal".into(),
                name: "thermal".into(),
                nodes: vec![node("thermal", "thermal_expansion")],
                maps: [(m.id.clone(), m)].into(),
                wires: vec![],
                boundary_inputs: vec![
                    PortRef::new("thermal", "alpha"),
                    PortRef::new("thermal", "dT"),
                ],
                boundary_outputs: vec![PortRef::new("thermal", "eps_th")],
                claims: vec![],
                parent_ids: vec![],
            }
        };
        let plan = MutationPlan {
            child_id: "coupled".into(),
            child_name: "Coupled".into(),
            description: String::new(),
            ops: vec![
                splice(),
                MutationOp::Rewire {
                    remove: None,
                    add: Wire::new("thermal", "eps_th", "stiffening", "eps_th"),
                },
                MutationOp::ExposeInput(PortRef::new("stiffening", "k")),
            ],
        };
        let (child, diff) = apply_plan(&[&beam, &thermal], &plan).unwrap();
        assert_eq!(child.id, "coupled");
        assert_eq!(
            child.parent_ids,
            vec!["beam".to_string(), "thermal".to_string()]
        );
        assert_eq!(
            diff.parent_digests,
            vec![beam.content_digest(), thermal.content_digest()]
        );
        assert_eq!(diff.preserved_maps.len(), 3);
        assert_eq!(diff.added_maps, vec!["thermal_stiffening".to_string()]);
        let r = validate_composition(&child);
        assert!(r.ok, "{:#?}", r.issues);

        // Deterministic: same inputs, same child digest.
        let (again, _) = apply_plan(&[&beam, &thermal], &plan).unwrap();
        assert_eq!(again.content_digest(), child.content_digest());

        // Failing op is reported with its index; nothing is returned.
        let mut bad = plan.clone();
        bad.ops.push(MutationOp::RemoveNode {
            instance_id: "ghost".into(),
        });
        let e = apply_plan(&[&beam, &thermal], &bad)
            .unwrap_err()
            .to_string();
        assert!(e.contains("op #3 (remove_node)"), "{e}");

        // Node id collisions between parents are rejected.
        assert!(merge_compositions(&[&beam, &beam]).is_err());
        assert!(apply_plan(&[], &plan).is_err());
    }

    #[test]
    fn conflicting_map_content_is_rejected() {
        let parent = beam();
        let mut clash = parent.maps["beam_rigidity"].clone();
        clash.equation = "different".into();
        let op = MutationOp::AddNode {
            node: node("rig2", "beam_rigidity"),
            map: clash,
        };
        assert!(apply_mutation(&parent, &op).is_err());
        let mismatched = MutationOp::AddNode {
            node: node("rig2", "other"),
            map: parent.maps["beam_rigidity"].clone(),
        };
        assert!(apply_mutation(&parent, &mismatched).is_err());
    }

    #[test]
    fn ops_roundtrip_through_json() {
        let ops = vec![
            splice(),
            MutationOp::AddClaim(Claim {
                id: "c".into(),
                name: "c".into(),
                statement_lean: "True".into(),
                description: String::new(),
                required_assumptions: vec![],
                proof_lean: None,
            }),
            MutationOp::ExposeInput(PortRef::new("a", "b")),
            MutationOp::UpdateDomain {
                map_id: "m".into(),
                port_name: "p".into(),
                new_domain: DomainBound::Positive,
            },
        ];
        let json = serde_json::to_string(&ops).unwrap();
        let back: Vec<MutationOp> = serde_json::from_str(&json).unwrap();
        assert_eq!(back, ops);
        assert!(json.contains(r#""op":"splice_node""#));
        assert!(json.contains(r#""op":"add_claim","id":"c""#));
    }
}
