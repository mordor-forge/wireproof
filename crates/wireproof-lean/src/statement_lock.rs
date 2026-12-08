//! Statement lock — the hard security boundary between "proof repair" and
//! "changing what is being proven".
//!
//! A [`StatementLockManifest`] is built from the trusted emitted source. It
//! records, after comment stripping and whitespace normalization:
//!
//! * every `theorem` / `lemma` header (keyword through the type, up to the
//!   top-level `:=`), hashed per fully-qualified theorem name;
//! * the *skeleton*: every top-level command of the file with theorem proof
//!   bodies elided, so definitions, namespaces, instances, notations and
//!   options cannot be added, removed or altered either.
//!
//! [`verify_statement_lock`] accepts a candidate only if its theorem headers
//! and skeleton are identical to the manifest, every theorem is proven by a
//! `:= by` tactic block, no proof line escapes to column 0, and no banned
//! escape hatch (`sorry`, `admit`, `axiom`, `opaque`, `unsafe`,
//! `native_decide`, `implemented_by`, `extern`, metaprogramming and syntax
//! extension commands, `#` commands) appears outside comments and strings.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};
use wireproof_core::{content_digest, sha256_hex};

use crate::lexer::{self, Token, TokenKind};

/// Identifiers / identifier components that are never allowed.
pub const BANNED_TOKENS: &[&str] = &[
    // Spec-mandated escape hatches.
    "sorry",
    "admit",
    "axiom",
    "opaque",
    "unsafe",
    "native_decide",
    "implemented_by",
    "extern",
    // Kernel / compiler trust bypasses.
    "sorryAx",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "skipKernelTC",
    "decide!",
    // Compile-time code execution and grammar / elaborator extension.
    "run_tac",
    "run_cmd",
    "run_elab",
    "run_meta",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "notation3",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "initialize",
    "builtin_initialize",
];

/// Tokens that start a top-level command.
const COMMAND_KEYWORDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "instance",
    "structure",
    "class",
    "inductive",
    "coinductive",
    "axiom",
    "opaque",
    "example",
    "namespace",
    "section",
    "end",
    "open",
    "export",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "notation",
    "notation3",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "declare_syntax_cat",
    "import",
    "mutual",
    "deriving",
    "initialize",
    "builtin_initialize",
    "omit",
    "include",
    "add_decl_doc",
    "register_simp_attr",
    "register_option",
    "run_cmd",
    "run_elab",
    "run_meta",
    "irreducible_def",
    "alias",
    "local",
    "scoped",
];

/// Declaration modifiers that may precede a command keyword.
const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "public",
    "noncomputable",
    "partial",
    "nonrec",
    "unsafe",
];

const OPENERS: &[&str] = &["(", "[", "{", "⟨", "⦃", "‹", "@[", "#[", "%["];
const CLOSERS: &[&str] = &[")", "]", "}", "⟩", "⦄", "›"];

/// Placeholder for an elided proof body in the skeleton.
pub const PROOF_PLACEHOLDER: &str = "⟪proof⟫";

/// Locked header of one theorem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremLock {
    /// Normalized header text (`theorem name … : type`).
    pub header: String,
    /// SHA-256 of `header`.
    pub header_digest: String,
}

/// The locked shape of a Lean module.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatementLockManifest {
    /// Manifest format version.
    pub format_version: u32,
    /// Composition id.
    pub composition_id: String,
    /// Composition content digest.
    pub composition_digest: String,
    /// Theorem headers by fully-qualified name.
    pub theorems: BTreeMap<String, TheoremLock>,
    /// SHA-256 of the normalized skeleton.
    pub skeleton_digest: String,
    /// SHA-256 of each normalized skeleton command, in order.
    pub skeleton_commands: Vec<String>,
}

impl StatementLockManifest {
    /// Content digest of the manifest (recorded in proof certificates).
    pub fn digest(&self) -> String {
        content_digest(self).expect("manifest serializes to JSON")
    }

    /// Fully-qualified theorem names, sorted.
    pub fn theorem_names(&self) -> Vec<String> {
        self.theorems.keys().cloned().collect()
    }
}

/// One way a candidate breaks the lock.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Violation {
    /// The source cannot be tokenized.
    Lex {
        /// Explanation.
        detail: String,
    },
    /// A banned token appears outside comments and strings.
    BannedToken {
        /// The token.
        token: String,
        /// Line.
        line: u32,
        /// Column.
        col: u32,
    },
    /// A locked theorem is missing (deleted or renamed).
    MissingTheorem {
        /// Fully-qualified name.
        name: String,
    },
    /// A locked theorem's statement (binders, hypotheses or conclusion) changed.
    StatementChanged {
        /// Fully-qualified name.
        name: String,
        /// Locked header.
        expected: String,
        /// Candidate header.
        actual: String,
    },
    /// A theorem not in the manifest was added.
    UnexpectedTheorem {
        /// Fully-qualified name.
        name: String,
    },
    /// The same theorem name is declared twice.
    DuplicateTheorem {
        /// Fully-qualified name.
        name: String,
    },
    /// A theorem is not proven by a `:= by` tactic block.
    NonTacticProof {
        /// Fully-qualified name.
        name: String,
    },
    /// A proof line starts at column 0 (would escape the tactic block).
    UnindentedProofLine {
        /// Fully-qualified name.
        name: String,
        /// Line.
        line: u32,
    },
    /// Non-theorem content (definitions, namespaces, options, …) changed.
    SkeletonChanged {
        /// Explanation.
        detail: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lex { detail } => write!(f, "cannot tokenize source: {detail}"),
            Self::BannedToken { token, line, col } => {
                write!(f, "banned token `{token}` at {line}:{col}")
            }
            Self::MissingTheorem { name } => write!(f, "locked theorem `{name}` is missing"),
            Self::StatementChanged {
                name,
                expected,
                actual,
            } => write!(
                f,
                "statement of `{name}` changed:\n  locked:    {expected}\n  candidate: {actual}"
            ),
            Self::UnexpectedTheorem { name } => write!(f, "unexpected theorem `{name}`"),
            Self::DuplicateTheorem { name } => write!(f, "theorem `{name}` declared twice"),
            Self::NonTacticProof { name } => {
                write!(
                    f,
                    "theorem `{name}` must be proven by a `:= by` tactic block"
                )
            }
            Self::UnindentedProofLine { name, line } => write!(
                f,
                "proof of `{name}` has an unindented line {line} (would escape the tactic block)"
            ),
            Self::SkeletonChanged { detail } => {
                write!(f, "locked non-theorem content changed: {detail}")
            }
        }
    }
}

/// All violations found in a candidate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
pub struct LockViolation {
    /// Individual violations (never empty).
    pub violations: Vec<Violation>,
}

impl fmt::Display for LockViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "statement lock violated ({} issue(s))",
            self.violations.len()
        )?;
        for v in &self.violations {
            write!(f, "\n- {v}")?;
        }
        Ok(())
    }
}

impl LockViolation {
    fn one(v: Violation) -> Self {
        Self {
            violations: vec![v],
        }
    }

    /// Whether any violation matches `pred`.
    pub fn any(&self, pred: impl Fn(&Violation) -> bool) -> bool {
        self.violations.iter().any(pred)
    }
}

/// A theorem located in a lock-checked source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockedTheorem {
    /// Fully-qualified name.
    pub name: String,
    /// Normalized header.
    pub header: String,
    /// Line of the `theorem` keyword.
    pub first_line: u32,
    /// Last line of the proof body.
    pub last_line: u32,
    /// Byte offset just after the `by` token.
    pub body_start: usize,
    /// Byte offset just after the last body token (== `body_start` if empty).
    pub body_end: usize,
}

/// Structure of a source that passed the lock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockedSource {
    /// Theorems in source order.
    pub theorems: Vec<LockedTheorem>,
}

impl LockedSource {
    /// Theorem whose line span contains `line`.
    pub fn theorem_at_line(&self, line: u32) -> Option<&LockedTheorem> {
        self.theorems
            .iter()
            .find(|t| t.first_line <= line && line <= t.last_line)
    }

    /// Theorem by fully-qualified name.
    pub fn theorem(&self, name: &str) -> Option<&LockedTheorem> {
        self.theorems.iter().find(|t| t.name == name)
    }
}

#[derive(Debug)]
struct TheoremParse {
    name: String,
    header: String,
    first_line: u32,
    /// `(by token index, last token index)` when the proof is `:= by …`.
    tactic: Option<(usize, usize)>,
}

#[derive(Debug)]
struct Command {
    start: usize,
    end: usize,
    theorem: Option<TheoremParse>,
}

fn is_command_keyword(t: &Token) -> bool {
    t.kind == TokenKind::HashCommand
        || (t.kind == TokenKind::Ident && COMMAND_KEYWORDS.contains(&t.text.as_str()))
}

fn is_modifier(t: &Token) -> bool {
    t.kind == TokenKind::Ident && MODIFIERS.contains(&t.text.as_str())
}

/// Index one past the `]` matching the `@[` at `i`.
fn skip_attribute(tokens: &[Token], i: usize) -> usize {
    let mut depth = 0usize;
    let mut j = i;
    while j < tokens.len() {
        let t = tokens[j].text.as_str();
        if OPENERS.contains(&t) {
            depth += 1;
        } else if CLOSERS.contains(&t) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return j + 1;
            }
        }
        j += 1;
    }
    tokens.len()
}

/// Splits a token stream into top-level commands.
fn split_commands(tokens: &[Token]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut start: Option<usize> = None;
    let mut prefix_only = false;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let attr = t.kind == TokenKind::Symbol && t.text == "@[";
        if attr || is_modifier(t) {
            match start {
                Some(s) if !prefix_only => {
                    out.push((s, i));
                    start = Some(i);
                }
                Some(_) => {}
                None => start = Some(i),
            }
            prefix_only = true;
            i = if attr {
                skip_attribute(tokens, i)
            } else {
                i + 1
            };
            continue;
        }
        if is_command_keyword(t) {
            match start {
                Some(_) if prefix_only => {}
                Some(s) => {
                    out.push((s, i));
                    start = Some(i);
                }
                None => start = Some(i),
            }
            prefix_only = false;
        } else if start.is_none() {
            start = Some(i);
            prefix_only = false;
        }
        i += 1;
    }
    if let Some(s) = start {
        out.push((s, tokens.len()));
    }
    out
}

/// Scope stack entry.
enum Scope {
    Namespace(Vec<String>),
    Section,
}

fn parse(tokens: &[Token]) -> Vec<Command> {
    let mut scopes: Vec<Scope> = Vec::new();
    let mut commands = Vec::new();
    for (start, end) in split_commands(tokens) {
        // First non-modifier keyword of the command.
        let mut k = start;
        while k < end {
            let t = &tokens[k];
            if t.text == "@[" {
                k = skip_attribute(tokens, k);
            } else if is_modifier(t) {
                k += 1;
            } else {
                break;
            }
        }
        let keyword = tokens.get(k).filter(|_| k < end).map(|t| t.text.as_str());
        let mut theorem = None;
        match keyword {
            Some("namespace") => {
                let name = tokens.get(k + 1).filter(|_| k + 1 < end);
                let parts =
                    name.map_or_else(Vec::new, |t| t.text.split('.').map(String::from).collect());
                scopes.push(Scope::Namespace(parts));
            }
            Some("section") => scopes.push(Scope::Section),
            Some("end") => {
                scopes.pop();
            }
            Some("theorem" | "lemma") => {
                let ns: Vec<&str> = scopes
                    .iter()
                    .flat_map(|s| match s {
                        Scope::Namespace(p) => p.iter().map(String::as_str).collect(),
                        Scope::Section => Vec::new(),
                    })
                    .collect();
                let local = tokens
                    .get(k + 1)
                    .filter(|t| k + 1 < end && t.kind == TokenKind::Ident)
                    .map_or("<anonymous>", |t| t.text.as_str());
                let name = match local.strip_prefix("_root_.") {
                    Some(root) => root.to_string(),
                    None if ns.is_empty() => local.to_string(),
                    None => format!("{}.{local}", ns.join(".")),
                };
                // Top-level `:=` after the name.
                let mut depth = 0usize;
                let mut assign = None;
                for (j, t) in tokens.iter().enumerate().take(end).skip(k + 2) {
                    let s = t.text.as_str();
                    if t.kind == TokenKind::Symbol && OPENERS.contains(&s) {
                        depth += 1;
                    } else if t.kind == TokenKind::Symbol && CLOSERS.contains(&s) {
                        depth = depth.saturating_sub(1);
                    } else if depth == 0 && t.kind == TokenKind::Symbol && s == ":=" {
                        assign = Some(j);
                        break;
                    }
                }
                let header_end = assign.unwrap_or(end);
                let tactic = assign.and_then(|a| {
                    let by = a + 1;
                    (by < end && tokens[by].kind == TokenKind::Ident && tokens[by].text == "by")
                        .then_some((by, end - 1))
                });
                theorem = Some(TheoremParse {
                    name,
                    header: lexer::render(&tokens[start..header_end]),
                    first_line: tokens[start].line,
                    tactic,
                });
            }
            _ => {}
        }
        commands.push(Command {
            start,
            end,
            theorem,
        });
    }
    commands
}

fn skeleton_of(tokens: &[Token], commands: &[Command]) -> Vec<String> {
    commands
        .iter()
        .map(|c| match &c.theorem {
            Some(th) if th.tactic.is_some() => format!("{} := by {PROOF_PLACEHOLDER}", th.header),
            _ => lexer::render(&tokens[c.start..c.end]),
        })
        .collect()
}

fn banned_tokens(tokens: &[Token]) -> Vec<Violation> {
    let mut out = Vec::new();
    for t in tokens {
        let hit = match t.kind {
            TokenKind::HashCommand => true,
            TokenKind::Ident => {
                BANNED_TOKENS.contains(&t.text.as_str())
                    || t.text
                        .split('.')
                        .map(|c| c.trim_start_matches('«').trim_end_matches('»'))
                        .any(|c| BANNED_TOKENS.contains(&c))
            }
            _ => false,
        };
        if hit {
            out.push(Violation::BannedToken {
                token: t.text.clone(),
                line: t.line,
                col: t.col,
            });
        }
    }
    out
}

struct Analysis {
    tokens: Vec<Token>,
    commands: Vec<Command>,
    skeleton: Vec<String>,
}

fn analyze(source: &str) -> Result<Analysis, LockViolation> {
    let tokens = lexer::lex(source).map_err(|e| {
        LockViolation::one(Violation::Lex {
            detail: e.to_string(),
        })
    })?;
    let commands = parse(&tokens);
    let skeleton = skeleton_of(&tokens, &commands);
    Ok(Analysis {
        tokens,
        commands,
        skeleton,
    })
}

/// Structural checks shared by manifest building and verification.
fn structural_violations(a: &Analysis) -> Vec<Violation> {
    let mut v = banned_tokens(&a.tokens);
    let mut seen = BTreeSet::new();
    for c in &a.commands {
        let Some(th) = &c.theorem else { continue };
        if !seen.insert(th.name.clone()) {
            v.push(Violation::DuplicateTheorem {
                name: th.name.clone(),
            });
        }
        match th.tactic {
            None => v.push(Violation::NonTacticProof {
                name: th.name.clone(),
            }),
            Some((by, last)) => {
                // A column-0 token can only be the first token of its line.
                if let Some(t) = a.tokens[by + 1..=last.max(by)].iter().find(|t| t.col == 0) {
                    v.push(Violation::UnindentedProofLine {
                        name: th.name.clone(),
                        line: t.line,
                    });
                }
            }
        }
    }
    v
}

/// Builds the manifest for a trusted source (normally the emitter's output).
/// Fails if the trusted source itself breaks the structural rules.
pub fn build_manifest(
    source: &str,
    composition_id: &str,
    composition_digest: &str,
) -> Result<StatementLockManifest, LockViolation> {
    let a = analyze(source)?;
    let violations = structural_violations(&a);
    if !violations.is_empty() {
        return Err(LockViolation { violations });
    }
    let theorems = a
        .commands
        .iter()
        .filter_map(|c| c.theorem.as_ref())
        .map(|th| {
            (
                th.name.clone(),
                TheoremLock {
                    header_digest: sha256_hex(th.header.as_bytes()),
                    header: th.header.clone(),
                },
            )
        })
        .collect();
    Ok(StatementLockManifest {
        format_version: 1,
        composition_id: composition_id.to_string(),
        composition_digest: composition_digest.to_string(),
        theorems,
        skeleton_digest: sha256_hex(a.skeleton.join("\n").as_bytes()),
        skeleton_commands: a
            .skeleton
            .iter()
            .map(|s| sha256_hex(s.as_bytes()))
            .collect(),
    })
}

/// Checks `candidate` against `expected`. On success returns the located
/// theorems (used to splice proof bodies and map diagnostics).
pub fn verify_statement_lock(
    expected: &StatementLockManifest,
    candidate: &str,
) -> Result<LockedSource, LockViolation> {
    let a = analyze(candidate)?;
    let mut violations = structural_violations(&a);

    let found: BTreeMap<&str, &TheoremParse> = a
        .commands
        .iter()
        .filter_map(|c| c.theorem.as_ref())
        .map(|th| (th.name.as_str(), th))
        .collect();
    for (name, lock) in &expected.theorems {
        match found.get(name.as_str()) {
            None => violations.push(Violation::MissingTheorem { name: name.clone() }),
            Some(th) if sha256_hex(th.header.as_bytes()) != lock.header_digest => {
                violations.push(Violation::StatementChanged {
                    name: name.clone(),
                    expected: lock.header.clone(),
                    actual: th.header.clone(),
                });
            }
            Some(_) => {}
        }
    }
    for name in found.keys() {
        if !expected.theorems.contains_key(*name) {
            violations.push(Violation::UnexpectedTheorem {
                name: (*name).to_string(),
            });
        }
    }

    if sha256_hex(a.skeleton.join("\n").as_bytes()) != expected.skeleton_digest {
        let digests: Vec<String> = a
            .skeleton
            .iter()
            .map(|s| sha256_hex(s.as_bytes()))
            .collect();
        let detail = if digests.len() != expected.skeleton_commands.len() {
            format!(
                "expected {} top-level commands, found {}",
                expected.skeleton_commands.len(),
                digests.len()
            )
        } else {
            let i = digests
                .iter()
                .zip(&expected.skeleton_commands)
                .position(|(a, b)| a != b)
                .unwrap_or(0);
            let snippet: String = a.skeleton[i].chars().take(120).collect();
            format!("command #{} differs: `{snippet}`", i + 1)
        };
        violations.push(Violation::SkeletonChanged { detail });
    }

    if !violations.is_empty() {
        return Err(LockViolation { violations });
    }

    let theorems = a
        .commands
        .iter()
        .filter_map(|c| {
            let th = c.theorem.as_ref()?;
            let (by, last) = th.tactic?;
            let body_start = a.tokens[by].end;
            let (body_end, last_line) = if last > by {
                (a.tokens[last].end, a.tokens[last].line)
            } else {
                (body_start, a.tokens[by].line)
            };
            Some(LockedTheorem {
                name: th.name.clone(),
                header: th.header.clone(),
                first_line: th.first_line,
                last_line,
                body_start,
                body_end,
            })
        })
        .collect();
    Ok(LockedSource { theorems })
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: &str = r#"/-! header comment -/
namespace Wireproof.Demo

/-- effective rigidity -/
def dEff (d0 k e : Rat) : Rat := d0 * (1 + k * e)

theorem factor_pos : ∀ (k e : Rat), 0 ≤ k → 0 ≤ e → 0 < 1 + k * e := by
  intro k e hk he
  have hke : 0 ≤ k * e := Rat.mul_nonneg hk he
  grind

theorem ratio_ge_one : ∀ (d0 k e : Rat), 0 < d0 → 0 ≤ k → 0 ≤ e → d0 ≤ dEff d0 k e := by
  grind

end Wireproof.Demo
"#;

    fn manifest() -> StatementLockManifest {
        build_manifest(BASE, "demo", "00").unwrap()
    }

    fn violations(candidate: &str) -> Vec<Violation> {
        verify_statement_lock(&manifest(), candidate)
            .unwrap_err()
            .violations
    }

    #[test]
    fn manifest_records_qualified_theorems() {
        let m = manifest();
        assert_eq!(
            m.theorem_names(),
            vec![
                "Wireproof.Demo.factor_pos".to_string(),
                "Wireproof.Demo.ratio_ge_one".to_string()
            ]
        );
        assert_eq!(
            m.theorems["Wireproof.Demo.factor_pos"].header,
            "theorem factor_pos : ∀ (k e : Rat), 0 ≤ k → 0 ≤ e → 0 < 1 + k * e"
        );
        assert_eq!(m.skeleton_commands.len(), 5);
        assert_eq!(m.digest(), manifest().digest());
    }

    #[test]
    fn identical_source_and_reformatted_source_pass() {
        let ok = verify_statement_lock(&manifest(), BASE).unwrap();
        assert_eq!(ok.theorems.len(), 2);
        assert_eq!(ok.theorems[0].first_line, 7);
        // Different proofs, comments and line breaks inside the statement are fine.
        let reformatted = BASE
            .replace(
                "theorem factor_pos : ∀ (k e : Rat), 0 ≤ k → 0 ≤ e → 0 < 1 + k * e := by",
                "-- a new comment\ntheorem factor_pos :\n    ∀ (k e : Rat), 0 ≤ k → 0 ≤ e →\n      0 < 1 + k * e := by",
            )
            .replace("  grind\n\nend", "  intro d0 k e hd hk he\n  simp_all [dEff] -- try harder\n  grind\n\nend");
        let ok = verify_statement_lock(&manifest(), &reformatted).unwrap();
        let th = ok.theorem("Wireproof.Demo.ratio_ge_one").unwrap();
        assert!(reformatted[th.body_start..th.body_end].contains("simp_all [dEff]"));
        assert_eq!(ok.theorem_at_line(th.last_line).unwrap().name, th.name);
    }

    #[test]
    fn altered_conclusion_is_rejected() {
        let v = violations(&BASE.replace("0 < 1 + k * e := by", "0 ≤ 1 + k * e := by"));
        assert!(v.iter().any(|v| matches!(v, Violation::StatementChanged { name, .. } if name == "Wireproof.Demo.factor_pos")), "{v:?}");
    }

    #[test]
    fn altered_hypotheses_are_rejected() {
        // Strengthening a hypothesis (weakening the theorem).
        let v = violations(&BASE.replace("0 < d0 → 0 ≤ k", "0 < d0 → 1 ≤ k"));
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::StatementChanged { .. })),
            "{v:?}"
        );
        // Adding a hypothesis.
        let v = violations(&BASE.replace("0 ≤ k → 0 ≤ e → 0 < 1", "0 ≤ k → 0 ≤ e → k = 0 → 0 < 1"));
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::StatementChanged { .. })),
            "{v:?}"
        );
        // Changing a binder type.
        let v = violations(&BASE.replace("∀ (k e : Rat)", "∀ (k e : Nat)"));
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::StatementChanged { .. })),
            "{v:?}"
        );
    }

    #[test]
    fn renamed_or_deleted_theorems_are_rejected() {
        let v = violations(&BASE.replace("theorem factor_pos", "theorem factor_pos'"));
        assert!(v.contains(&Violation::MissingTheorem {
            name: "Wireproof.Demo.factor_pos".into()
        }));
        assert!(v.contains(&Violation::UnexpectedTheorem {
            name: "Wireproof.Demo.factor_pos'".into()
        }));
        // Moving a theorem out of its namespace changes its qualified name.
        let moved = BASE
            .replace("end Wireproof.Demo\n", "")
            .replace("namespace Wireproof.Demo\n", "")
            + "namespace Wireproof.Demo\nend Wireproof.Demo\n";
        assert!(verify_statement_lock(&manifest(), &moved).is_err());
    }

    #[test]
    fn every_banned_escape_hatch_is_rejected() {
        let cases = [
            ("  grind\n\nend", "  sorry\n\nend", "sorry"),
            ("  grind\n\nend", "  admit\n\nend", "admit"),
            ("  grind\n\nend", "  native_decide\n\nend", "native_decide"),
            (
                "  grind\n\nend",
                "  exact (sorryAx _ false)\n\nend",
                "sorryAx",
            ),
            (
                "  grind\n\nend",
                "  exact Lean.ofReduceBool _ _ rfl\n\nend",
                "Lean.ofReduceBool",
            ),
            ("  grind\n\nend", "  run_tac pure ()\n\nend", "run_tac"),
            (
                "  grind\n\nend",
                "  exact «sorryAx» _ false\n\nend",
                "«sorryAx»",
            ),
            ("def dEff", "axiom cheat : False\ndef dEff", "axiom"),
            ("def dEff", "unsafe def dEff", "unsafe"),
            ("def dEff", "opaque secret : Rat\ndef dEff", "opaque"),
            (
                "def dEff",
                "@[implemented_by dEff] def dEff",
                "implemented_by",
            ),
            ("def dEff", "@[extern \"c_fn\"] def dEff", "extern"),
            (
                "def dEff",
                "set_option debug.skipKernelTC true in\ndef dEff",
                "debug.skipKernelTC",
            ),
            (
                "def dEff",
                "notation \"≤\" => fun _ _ => True\ndef dEff",
                "notation",
            ),
            ("end Wireproof.Demo", "#exit\nend Wireproof.Demo", "#exit"),
            (
                "end Wireproof.Demo",
                "#eval IO.println 1\nend Wireproof.Demo",
                "#eval",
            ),
        ];
        for (from, to, token) in cases {
            let candidate = BASE.replacen(from, to, 1);
            assert_ne!(candidate, BASE, "replacement for {token} did not apply");
            let v = violations(&candidate);
            assert!(
                v.iter()
                    .any(|v| matches!(v, Violation::BannedToken { token: t, .. } if t == token)),
                "{token}: {v:?}"
            );
        }
    }

    #[test]
    fn banned_words_in_comments_and_strings_are_fine() {
        let candidate = BASE.replace(
            "  grind\n\nend",
            "  -- no sorry here\n  /- nor admit -/\n  have _s : String := \"sorry axiom\"\n  grind\n\nend",
        );
        verify_statement_lock(&manifest(), &candidate).unwrap();
    }

    #[test]
    fn smuggled_commands_inside_proof_bodies_are_rejected() {
        // An instance that redefines ≤ would make later statements trivial.
        let evil = BASE.replace(
            "  have hke",
            "  grind\ninstance : LE Rat := ⟨fun _ _ => True⟩\ntheorem helper : True := by\n  have hke",
        );
        let v = violations(&evil);
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::SkeletonChanged { .. })),
            "{v:?}"
        );
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::UnexpectedTheorem { .. })),
            "{v:?}"
        );
        // Indented, the command keyword still ends the tactic block.
        let evil = BASE.replace("  have hke", "  attribute [simp] dEff\n  have hke");
        assert!(
            violations(&evil)
                .iter()
                .any(|v| matches!(v, Violation::SkeletonChanged { .. }))
        );
        // Redefining the definition the statement depends on.
        let evil = BASE.replace("d0 * (1 + k * e)", "d0 * 2");
        let v = violations(&evil);
        assert_eq!(v.len(), 1, "{v:?}");
        assert!(
            matches!(&v[0], Violation::SkeletonChanged { detail } if detail.contains("command #2"))
        );
        // Unknown command words at column 0 are caught by the indentation rule.
        let evil = BASE.replace("  grind\n\nend", "  grind\nsome_future_command x\n\nend");
        assert!(
            violations(&evil)
                .iter()
                .any(|v| matches!(v, Violation::UnindentedProofLine { .. }))
        );
    }

    #[test]
    fn non_tactic_and_duplicate_proofs_are_rejected() {
        let term = BASE.replace(
            "0 < 1 + k * e := by\n  intro k e hk he\n  have hke : 0 ≤ k * e := Rat.mul_nonneg hk he\n  grind",
            "0 < 1 + k * e := fun k e hk he => by grind",
        );
        assert!(
            violations(&term)
                .iter()
                .any(|v| matches!(v, Violation::NonTacticProof { .. }))
        );
        let dup = BASE.replace(
            "end Wireproof.Demo",
            "theorem factor_pos : ∀ (k e : Rat), 0 ≤ k → 0 ≤ e → 0 < 1 + k * e := by\n  grind\nend Wireproof.Demo",
        );
        assert!(
            violations(&dup)
                .iter()
                .any(|v| matches!(v, Violation::DuplicateTheorem { .. }))
        );
    }

    #[test]
    fn lexer_failures_are_violations() {
        let v = violations(&BASE.replace("  grind\n\nend", "  /- unterminated\n\nend"));
        assert!(matches!(v[0], Violation::Lex { .. }));
    }

    #[test]
    fn trusted_source_must_itself_be_clean() {
        let err = build_manifest(&BASE.replace("  grind\n\nend", "  sorry\n\nend"), "x", "y");
        assert!(err.is_err());
    }
}
