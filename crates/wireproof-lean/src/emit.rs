//! Lean 4 module emitter.
//!
//! The emitted module only needs Lean core (`Rat` and the `grind` tactic are
//! built in; no Mathlib). It contains, inside `namespace Wireproof.<id>`:
//!
//! * one `def <map>.<output>` per law-map output with a `lean_expr`;
//! * one `def <map>.<port>_dom : Rat → Prop` per numeric port domain;
//! * an `Inputs` structure for the boundary inputs, `Inputs.admissible`, and
//!   one `Inputs.<node>_<port>` composition equation per boundary output;
//! * one `theorem <claim> : <statement> := by <proof>` per claim.
//!
//! A [`StatementLockManifest`] is derived from the emitted text itself.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use wireproof_core::domain::lean_literal;
use wireproof_core::graph::{Composition, LawMap, Port, is_lean_ident};

use crate::lexer::{TokenKind, lex};
use crate::statement_lock::{BANNED_TOKENS, LockViolation, StatementLockManifest, build_manifest};

/// Default tactic for claims without `proof_lean`.
pub const DEFAULT_PROOF: &str = "grind";

/// Lean keywords that cannot be used as binder or claim names.
const LEAN_KEYWORDS: &[&str] = &[
    "at",
    "by",
    "do",
    "else",
    "end",
    "fun",
    "have",
    "if",
    "in",
    "let",
    "match",
    "show",
    "then",
    "with",
    "where",
    "from",
    "for",
    "mut",
    "return",
    "try",
    "catch",
    "finally",
    "unless",
    "Type",
    "Prop",
    "Sort",
    "theorem",
    "lemma",
    "def",
    "instance",
    "structure",
    "class",
    "namespace",
    "section",
    "open",
    "import",
    "variable",
    "universe",
    "example",
    "deriving",
    "calc",
    "suffices",
    "obtain",
    "local",
    "scoped",
    "private",
    "protected",
    "noncomputable",
];

/// Emitter output.
#[derive(Debug, Clone)]
pub struct EmittedLean {
    /// Lean namespace of the module.
    pub namespace: String,
    /// Lean source text.
    pub source: String,
    /// Statement lock derived from `source`.
    pub manifest: StatementLockManifest,
}

/// Emission failures.
#[derive(Debug, thiserror::Error)]
pub enum EmitError {
    /// A symbol or claim id cannot be used in Lean.
    #[error("cannot emit `{name}`: {reason}")]
    InvalidName {
        /// Offending name.
        name: String,
        /// Why.
        reason: String,
    },
    /// The emitted source failed its own lock checks (e.g. a banned token in a proof).
    #[error("emitted source is not lockable: {0}")]
    Lock(#[from] LockViolation),
}

/// Replaces characters outside `[A-Za-z0-9_]` with `_` (and prefixes a leading digit).
pub fn sanitize(name: &str) -> String {
    let mut s: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() || s.starts_with(|c: char| c.is_ascii_digit()) {
        s.insert(0, '_');
    }
    s
}

/// Checks a name used as a binder or declaration name: a plain identifier,
/// neither a keyword nor a banned token.
fn check_binder(name: &str, ctx: &str) -> Result<(), EmitError> {
    let bad = |reason: &str| EmitError::InvalidName {
        name: name.to_string(),
        reason: format!("{reason} ({ctx})"),
    };
    if !is_lean_ident(name) {
        return Err(bad("not a Lean identifier"));
    }
    if LEAN_KEYWORDS.contains(&name) {
        return Err(bad("is a Lean keyword"));
    }
    if BANNED_TOKENS.contains(&name) {
        return Err(bad("is a banned token"));
    }
    Ok(())
}

/// Makes `s` safe inside any comment the emitter writes, block (`/-- … -/`)
/// or line (`-- …`).
fn doc(s: &str) -> String {
    // Keep comments single-line (a newline would end a `--` comment and let
    // the rest run as Lean), unable to close early or to open a nested block
    // comment (Lean block comments nest).
    s.replace("-/", "- /")
        .replace("/-", "/ -")
        .replace('\n', " ")
}

fn parenthesize(expr: &str) -> String {
    if expr.contains(' ') && !(expr.starts_with('(') && expr.ends_with(')')) {
        format!("({expr})")
    } else {
        expr.to_string()
    }
}

/// `(output name, Lean expression)` pairs from a map's `lean_expr`.
fn output_exprs(map: &LawMap) -> Vec<(String, String)> {
    let Some(src) = map.lean_expr.as_deref() else {
        return Vec::new();
    };
    if map.outputs.len() == 1 && !src.contains(":=") {
        return vec![(map.outputs[0].name.clone(), src.trim().to_string())];
    }
    src.split(';')
        .filter_map(|part| {
            let (sym, expr) = part.split_once(":=")?;
            let sym = sym.trim();
            let port = map
                .outputs
                .iter()
                .find(|p| p.symbol == sym || p.name == sym)?;
            Some((port.name.clone(), expr.trim().to_string()))
        })
        .collect()
}

fn binders_for_expr(ports: &[Port], expr: &str) -> String {
    if ports.is_empty() {
        return String::new();
    }
    let used: Option<BTreeSet<String>> = lex(expr).ok().map(|toks| {
        toks.into_iter()
            .filter(|t| t.kind == TokenKind::Ident)
            .map(|t| t.text)
            .collect()
    });
    let all_syms: BTreeSet<&str> = ports.iter().map(|p| p.symbol.as_str()).collect();
    let names: Vec<String> = ports
        .iter()
        .map(|p| {
            let sym = p.symbol.as_str();
            let is_unused = used.as_ref().is_some_and(|u| !u.contains(sym));
            if is_unused && !sym.starts_with('_') && !all_syms.contains(format!("_{sym}").as_str())
            {
                format!("_{sym}")
            } else {
                sym.to_string()
            }
        })
        .collect();
    format!(" ({} : Rat)", names.join(" "))
}

fn field(node: &str, port: &str) -> String {
    sanitize(&format!("{node}_{port}"))
}

struct Ctx<'a> {
    comp: &'a Composition,
    /// Maps whose outputs were emitted, by `(map_id, output_name)`.
    defined: BTreeSet<(String, String)>,
}

impl Ctx<'_> {
    /// Lean term for `node.port` over the boundary inputs `i`, if derivable.
    fn output_term(&self, node: &str, port: &str, depth: usize) -> Option<String> {
        if depth > self.comp.nodes.len() {
            return None; // feedback / cycle
        }
        let map = self.comp.map_of(node)?;
        if !self.defined.contains(&(map.id.clone(), port.to_string())) {
            return None;
        }
        let mut term = format!("{}.{}", sanitize(&map.id), sanitize(port));
        for input in &map.inputs {
            let arg = if self
                .comp
                .boundary_inputs
                .iter()
                .any(|r| r.node == node && r.port == input.name)
            {
                format!("i.{}", field(node, &input.name))
            } else {
                let wire = self.comp.wires.iter().find(|w| {
                    w.to_node == node && w.to_port == input.name && w.feedback.is_none()
                })?;
                let inner = self.output_term(&wire.from_node, &wire.from_port, depth + 1)?;
                match wire.scale {
                    Some(s) => format!("({} * {})", lean_literal(s), parenthesize(&inner)),
                    None => parenthesize(&inner),
                }
            };
            let _ = write!(term, " {arg}");
        }
        Some(term)
    }
}

/// Emits the Lean module and its statement lock for `comp`.
pub fn emit_lean(comp: &Composition) -> Result<EmittedLean, EmitError> {
    let digest = comp.content_digest();
    let namespace = format!("Wireproof.{}", sanitize(&comp.id));
    let mut s = String::new();

    let _ = writeln!(s, "/-!");
    let _ = writeln!(s, "# wireproof: {}", doc(&comp.name));
    let _ = writeln!(s);
    let _ = writeln!(s, "* composition: `{}`", doc(&comp.id));
    let _ = writeln!(s, "* composition digest: `sha256:{digest}`");
    if !comp.parent_ids.is_empty() {
        let _ = writeln!(s, "* parents: {}", doc(&comp.parent_ids.join(", ")));
    }
    let _ = writeln!(s);
    let _ = writeln!(
        s,
        "Generated by wireproof. Statement-locked: every declaration, theorem name and theorem"
    );
    let _ = writeln!(
        s,
        "statement is fixed by the composition digest; only the tactic proofs after `:= by` may change."
    );
    let _ = writeln!(s, "-/");
    let _ = writeln!(s);
    let _ = writeln!(s, "namespace {namespace}");

    // ---- law maps ---------------------------------------------------------
    let mut ctx = Ctx {
        comp,
        defined: BTreeSet::new(),
    };
    for map in comp.maps.values() {
        let _ = writeln!(s);
        let _ = writeln!(s, "/-! ## Law map `{}` -/", doc(&map.id));
        let exprs = output_exprs(map);
        if !exprs.is_empty() {
            for p in &map.inputs {
                check_binder(&p.symbol, &format!("input of map {}", map.id))?;
            }
        }
        for (out, expr) in exprs {
            let port = map
                .output(&out)
                .expect("output_exprs only returns known outputs");
            let _ = writeln!(s);
            let _ = writeln!(
                s,
                "/-- `{}` v{} — {}: `{}` ({}) -/",
                doc(&map.id),
                doc(&map.version),
                doc(&map.name),
                doc(&map.equation),
                doc(&port.unit_label)
            );
            let _ = writeln!(
                s,
                "def {}.{}{} : Rat :=\n  {expr}",
                sanitize(&map.id),
                sanitize(&out),
                binders_for_expr(&map.inputs, &expr)
            );
            ctx.defined.insert((map.id.clone(), out));
        }
        for a in &map.assumptions {
            let _ = writeln!(s);
            let _ = writeln!(s, "-- assumption `{}`: {}", doc(&a.id), doc(&a.expression));
        }
        for port in map.inputs.iter().chain(&map.outputs) {
            if let Some(pred) = port.domain.lean_predicate("x") {
                let _ = writeln!(s);
                let _ = writeln!(
                    s,
                    "/-- Admissible domain of `{}.{}`: {} -/",
                    doc(&map.id),
                    doc(&port.name),
                    doc(&port.domain.to_string())
                );
                let param = if pred == "True" { "_x" } else { "x" };
                let _ = writeln!(
                    s,
                    "def {}.{}_dom ({param} : Rat) : Prop :=\n  {pred}",
                    sanitize(&map.id),
                    sanitize(&port.name)
                );
            }
        }
    }

    // ---- composition ------------------------------------------------------
    if !comp.boundary_inputs.is_empty() {
        let _ = writeln!(s);
        let _ = writeln!(s, "/-! ## Composition `{}` -/", doc(&comp.id));
        let _ = writeln!(s);
        let _ = writeln!(s, "/-- Boundary inputs of `{}`. -/", doc(&comp.id));
        let _ = writeln!(s, "structure Inputs where");
        let mut conj = Vec::new();
        for r in &comp.boundary_inputs {
            let f = field(&r.node, &r.port);
            let _ = writeln!(s, "  {f} : Rat");
            if let Some(map) = comp.map_of(&r.node) {
                if map
                    .input(&r.port)
                    .is_some_and(|p| p.domain.lean_predicate("x").is_some())
                {
                    conj.push(format!(
                        "{}.{}_dom i.{f}",
                        sanitize(&map.id),
                        sanitize(&r.port)
                    ));
                }
            }
        }
        let _ = writeln!(s);
        let _ = writeln!(
            s,
            "/-- Every boundary input lies in its admissible domain. -/"
        );
        let body = if conj.is_empty() {
            "True".to_string()
        } else {
            conj.join(" ∧\n    ")
        };
        let _ = writeln!(s, "def Inputs.admissible (i : Inputs) : Prop :=\n  {body}");
        for r in &comp.boundary_outputs {
            let Some(term) = ctx.output_term(&r.node, &r.port, 0) else {
                let _ = writeln!(s);
                let _ = writeln!(
                    s,
                    "-- `{}.{}`: no closed-form composition equation (missing lean_expr or feedback)",
                    doc(&r.node),
                    doc(&r.port)
                );
                continue;
            };
            let _ = writeln!(s);
            let _ = writeln!(
                s,
                "/-- Composition equation for boundary output `{}.{}`. -/",
                doc(&r.node),
                doc(&r.port)
            );
            let _ = writeln!(
                s,
                "def Inputs.{} (i : Inputs) : Rat :=\n  {term}",
                field(&r.node, &r.port)
            );
        }
    }

    // ---- claims -----------------------------------------------------------
    if !comp.claims.is_empty() {
        let _ = writeln!(s);
        let _ = writeln!(s, "/-! ## Claims -/");
    }
    for claim in &comp.claims {
        check_binder(&claim.id, "claim id")?;
        if claim.statement_lean.contains("--") || claim.statement_lean.contains("/-") {
            return Err(EmitError::InvalidName {
                name: claim.id.clone(),
                reason: "claim statements must not contain comments".into(),
            });
        }
        let mut docline = doc(&claim.name);
        if !claim.description.is_empty() {
            let _ = write!(docline, ". {}", doc(&claim.description));
        }
        if !claim.required_assumptions.is_empty() {
            let _ = write!(
                docline,
                " Requires: {}.",
                doc(&claim.required_assumptions.join(", "))
            );
        }
        let statement = claim
            .statement_lean
            .trim()
            .lines()
            .map(str::trim)
            .collect::<Vec<_>>()
            .join("\n    ");
        let proof = claim.proof_lean.as_deref().unwrap_or(DEFAULT_PROOF);
        let proof = indent_proof(proof);
        let _ = writeln!(s);
        let _ = writeln!(s, "/-- {docline} -/");
        let _ = writeln!(s, "theorem {} :\n    {statement} := by\n{proof}", claim.id);
    }

    let _ = writeln!(s);
    let _ = writeln!(s, "end {namespace}");

    let manifest = build_manifest(&s, &comp.id, &digest)?;
    Ok(EmittedLean {
        namespace,
        source: s,
        manifest,
    })
}

/// Dedents `body` and indents every non-empty line by two spaces.
pub fn indent_proof(body: &str) -> String {
    let lines: Vec<&str> = body.trim_matches('\n').lines().collect();
    let common = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    lines
        .iter()
        .map(|l| {
            if l.trim().is_empty() {
                String::new()
            } else {
                format!("  {}", &l[common.min(l.len() - l.trim_start().len())..])
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::statement_lock::verify_statement_lock;
    use wireproof_core::dimension::Dimension;
    use wireproof_core::domain::DomainBound;
    use wireproof_core::graph::{Claim, NodeInstance, PortRef, Wire};

    fn port(name: &str, dim: Dimension, domain: DomainBound) -> Port {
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

    fn law(id: &str, inputs: Vec<Port>, outputs: Vec<Port>, expr: &str) -> LawMap {
        LawMap {
            id: id.into(),
            version: "1".into(),
            name: id.into(),
            inputs,
            outputs,
            assumptions: vec![],
            equation: expr.into(),
            lean_expr: Some(expr.into()),
            provenance: None,
            domain_tag: None,
        }
    }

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
            "E * I",
        );
        let defl = law(
            "tip_deflection",
            vec![
                port("F", Dimension::force(), DomainBound::NonNegative),
                port("L", Dimension::length(), DomainBound::closed(0.1, 10.0)),
                port("D", Dimension::flexural_rigidity(), DomainBound::Positive),
            ],
            vec![port("delta", Dimension::length(), DomainBound::NonNegative)],
            "F * L ^ 3 / (3 * D)",
        );
        Composition {
            id: "beam-flexure".into(),
            name: "Beam".into(),
            nodes: vec![
                NodeInstance {
                    instance_id: "rigidity".into(),
                    map_id: "beam_rigidity".into(),
                    label: String::new(),
                },
                NodeInstance {
                    instance_id: "deflection".into(),
                    map_id: "tip_deflection".into(),
                    label: String::new(),
                },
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
            claims: vec![Claim {
                id: "rigidity_pos".into(),
                name: "Rigidity is positive".into(),
                statement_lean: "∀ (E I : Rat), 0 < E → 0 < I → 0 < beam_rigidity.D E I".into(),
                description: String::new(),
                required_assumptions: vec![],
                proof_lean: Some("intro E I hE hI\nexact Rat.mul_pos hE hI".into()),
            }],
            parent_ids: vec![],
        }
    }

    #[test]
    fn emits_definitions_domains_composition_and_claims() {
        let out = emit_lean(&beam()).unwrap();
        let src = &out.source;
        assert_eq!(out.namespace, "Wireproof.beam_flexure");
        assert!(src.contains("namespace Wireproof.beam_flexure\n"));
        assert!(src.contains("def beam_rigidity.D (E I : Rat) : Rat :=\n  E * I"));
        assert!(src.contains("def tip_deflection.L_dom (x : Rat) : Prop :=\n  0.1 ≤ x ∧ x ≤ 10"));
        assert!(src.contains("structure Inputs where\n  rigidity_E : Rat"));
        assert!(src.contains(
            "def Inputs.deflection_delta (i : Inputs) : Rat :=\n  tip_deflection.delta i.deflection_F i.deflection_L (beam_rigidity.D i.rigidity_E i.rigidity_I)"
        ));
        assert!(src.contains(
            "theorem rigidity_pos :\n    ∀ (E I : Rat), 0 < E → 0 < I → 0 < beam_rigidity.D E I := by\n  intro E I hE hI\n  exact Rat.mul_pos hE hI"
        ));
        assert!(src.contains(&format!("sha256:{}", beam().content_digest())));
        assert!(src.trim_end().ends_with("end Wireproof.beam_flexure"));
        assert_eq!(
            out.manifest.theorem_names(),
            vec!["Wireproof.beam_flexure.rigidity_pos".to_string()]
        );
        assert_eq!(out.manifest.composition_digest, beam().content_digest());
        verify_statement_lock(&out.manifest, src).unwrap();
    }

    #[test]
    fn emission_is_deterministic_and_digest_bound() {
        let a = emit_lean(&beam()).unwrap();
        let b = emit_lean(&beam()).unwrap();
        assert_eq!(a.source, b.source);
        assert_eq!(a.manifest, b.manifest);
        let mut changed = beam();
        changed.claims[0].statement_lean =
            "∀ (E I : Rat), 0 < E → 0 < I → 0 ≤ beam_rigidity.D E I".into();
        let c = emit_lean(&changed).unwrap();
        assert_ne!(a.manifest.digest(), c.manifest.digest());
        // The old source no longer satisfies the new lock.
        assert!(verify_statement_lock(&c.manifest, &a.source).is_err());
    }

    #[test]
    fn default_proof_and_scaled_wires() {
        let mut comp = beam();
        comp.claims[0].proof_lean = None;
        comp.wires[0].scale = Some(0.5);
        let out = emit_lean(&comp).unwrap();
        assert!(out.source.contains(":= by\n  grind\n"));
        assert!(
            out.source
                .contains("(0.5 * (beam_rigidity.D i.rigidity_E i.rigidity_I))")
        );
    }

    #[test]
    fn rejects_unsafe_names_and_banned_proofs() {
        let mut comp = beam();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[0].symbol = "fun".into();
        assert!(matches!(
            emit_lean(&comp),
            Err(EmitError::InvalidName { .. })
        ));
        let mut comp = beam();
        comp.maps.get_mut("beam_rigidity").unwrap().inputs[0].symbol = "sorry".into();
        assert!(matches!(
            emit_lean(&comp),
            Err(EmitError::InvalidName { .. })
        ));
        let mut comp = beam();
        comp.claims[0].proof_lean = Some("sorry".into());
        assert!(matches!(emit_lean(&comp), Err(EmitError::Lock(_))));
        let mut comp = beam();
        comp.claims[0].id = "bad id".into();
        assert!(emit_lean(&comp).is_err());
        // A doc comment cannot be closed early by a crafted name.
        let mut comp = beam();
        comp.name = "x -/ axiom evil : False /-".into();
        let out = emit_lean(&comp).unwrap();
        assert!(!out.source.contains("x -/ axiom"));
    }

    #[test]
    fn line_comment_fields_cannot_inject_commands() {
        let injected = "x\ninstance : Inhabited Nat := ⟨1⟩";
        let mut comp = beam();
        comp.maps
            .get_mut("beam_rigidity")
            .unwrap()
            .assumptions
            .push(wireproof_core::graph::Assumption {
                id: injected.into(),
                expression: injected.into(),
                description: String::new(),
            });
        // An output without a closed form is reported in a `--` comment.
        comp.boundary_outputs.push(PortRef::new(injected, injected));
        let out = emit_lean(&comp).unwrap();
        assert!(
            !out.source.lines().any(|l| l.starts_with("instance")),
            "{}",
            out.source
        );
        assert!(out.source.contains("-- assumption `x instance"));
        assert!(out.source.contains("-- `x instance"));
    }

    #[test]
    fn claim_ids_cannot_be_lean_keywords() {
        for id in ["end", "theorem", "namespace", "fun", "sorry"] {
            let mut comp = beam();
            comp.claims[0].id = id.into();
            assert!(
                matches!(emit_lean(&comp), Err(EmitError::InvalidName { .. })),
                "claim id `{id}` was emitted"
            );
        }
    }

    #[test]
    fn unused_binders_are_prefixed_without_changing_arity() {
        let mut comp = beam();
        let m = comp.maps.get_mut("beam_rigidity").unwrap();
        m.outputs
            .push(port("E_only", Dimension::pressure(), DomainBound::Real));
        m.lean_expr = Some("D := E * I; E_only := E".into());
        let out = emit_lean(&comp).unwrap();
        assert!(
            out.source
                .contains("def beam_rigidity.D (E I : Rat) : Rat :=\n  E * I"),
            "{}",
            out.source
        );
        assert!(
            out.source
                .contains("def beam_rigidity.E_only (E _I : Rat) : Rat :=\n  E"),
            "{}",
            out.source
        );
        assert!(
            out.source
                .contains("def beam_rigidity.E_only_dom (_x : Rat) : Prop :=\n  True"),
            "{}",
            out.source
        );
        verify_statement_lock(&out.manifest, &out.source).unwrap();
    }

    #[test]
    fn proof_indentation() {
        assert_eq!(indent_proof("    a\n      b\n\n    c"), "  a\n    b\n\n  c");
        assert_eq!(indent_proof("grind"), "  grind");
    }
}
