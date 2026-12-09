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
    // Kernel / compiler trust bypasses, including every axiom of Lean 4.36's
    // `Init` other than propext, Classical.choice and Quot.sound.
    "sorryAx",
    "lcProof",
    "lcCast",
    "lcErased",
    "lcUnreachable",
    "lcAny",
    "lcVoid",
    "lcInv",
    "isScalarObj",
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

/// Identifier-like tokens that start a top-level command: every leading
/// token of Lean 4.36's `command` parser category (with `import Lean`; `#…`
/// commands are banned separately), plus common Mathlib declaration words.
/// Lean starts a new command at any of these *regardless of indentation*,
/// so each one must split commands here. `live_command_keywords_are_complete`
/// re-derives the table from the installed toolchain.
const COMMAND_KEYWORDS: &[&str] = &[
    "abbrev",
    "assert_not_exists",
    "assert_not_imported",
    "attribute",
    "axiom",
    "binder_predicate",
    "builtin_cbv_simproc",
    "builtin_cbv_simproc_decl",
    "builtin_cbv_simproc_pattern",
    "builtin_dsimproc",
    "builtin_dsimproc_decl",
    "builtin_grind_propagator",
    "builtin_initialize",
    "builtin_simproc",
    "builtin_simproc_decl",
    "builtin_simproc_pattern",
    "cbv_simproc",
    "cbv_simproc_decl",
    "cbv_simproc_pattern",
    "class",
    "coinductive",
    "declare_bitwise_int_theorems",
    "declare_bitwise_uint_theorems",
    "declare_command_config_elab",
    "declare_command_config_elab_legacy",
    "declare_config_elab",
    "declare_config_elab_legacy",
    "declare_core_config_elab",
    "declare_decidable_int_quantifiers",
    "declare_decidable_uint_quantifiers",
    "declare_eval_bin",
    "declare_eval_bin_bitwise",
    "declare_eval_bin_bool_pred",
    "declare_int_theorems",
    "declare_simp_like_tactic",
    "declare_sint_simprocs",
    "declare_syntax_cat",
    "declare_term_config_elab",
    "declare_uint_simprocs",
    "declare_uint_theorems",
    "def",
    "def_eval_config_item",
    "deprecated_module",
    "deprecated_syntax",
    "deriving",
    "docs_to_verso",
    "dsimproc",
    "dsimproc_decl",
    "elab",
    "elab_rules",
    "elab_stx_quot",
    "end",
    "example",
    "export",
    "gen_injective_theorems",
    "grind_annotated",
    "grind_pattern",
    "grind_propagator",
    "import",
    "include",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "init_grind_norm",
    "init_quot",
    "initialize",
    "instance",
    "local",
    "macro",
    "macro_rules",
    "mutual",
    "namespace",
    "norm_cast_add_elim",
    "notation",
    "omit",
    "opaque",
    "open",
    "postfix",
    "prefix",
    "recall",
    "recall?",
    "recommended_spelling",
    "register_builtin_option",
    "register_error_explanation",
    "register_grind_attr",
    "register_label_attr",
    "register_linter_set",
    "register_option",
    "register_simp_attr",
    "register_sym_dsimp",
    "register_sym_simp",
    "register_sym_simp_attr",
    "register_tactic_tag",
    "register_try?_tactic",
    "reprove",
    "reset_grind_attrs",
    "run_cmd",
    "run_elab",
    "run_meta",
    "scoped",
    "seal",
    "section",
    "set_library_suggestions",
    "set_option",
    "show_panel_widgets",
    "simproc",
    "simproc_decl",
    "simproc_pattern",
    "structure",
    "syntax",
    "tactic_extension",
    "test_extern",
    "theorem",
    "unif_hint",
    "universe",
    "unlock_limits",
    "unseal",
    "variable",
    "with_weak_namespace",
    // Mathlib / Batteries declaration words.
    "lemma",
    "irreducible_def",
    "alias",
    "notation3",
];

/// Declaration modifiers that may precede a command keyword.
const MODIFIERS: &[&str] = &[
    "meta",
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
    /// A string literal contains `{`: Lean may read it as an interpolated
    /// string (`s!"…"`, `dbg_trace "…"`, …) whose braces hold live code, so
    /// its tokenization is ambiguous.
    InterpolatedString {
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
            Self::InterpolatedString { line, col } => write!(
                f,
                "string literal with `{{` at {line}:{col} (possible interpolation hiding code)"
            ),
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
                // Top-level `:=` after the name, skipping `:=` owned by
                // unparenthesized `let` bindings inside the theorem statement.
                let mut depth = 0usize;
                let mut pending_let_assigns = 0usize;
                let mut assign = None;
                for (j, t) in tokens.iter().enumerate().take(end).skip(k + 2) {
                    let s = t.text.as_str();
                    if t.kind == TokenKind::Symbol && OPENERS.contains(&s) {
                        depth += 1;
                    } else if t.kind == TokenKind::Symbol && CLOSERS.contains(&s) {
                        depth = depth.saturating_sub(1);
                    } else if depth == 0 && t.kind == TokenKind::Ident && s == "let" {
                        pending_let_assigns += 1;
                    } else if depth == 0 && t.kind == TokenKind::Symbol && s == ":=" {
                        if pending_let_assigns > 0 {
                            pending_let_assigns -= 1;
                        } else {
                            assign = Some(j);
                            break;
                        }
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
            TokenKind::Str if t.text.contains('{') => {
                out.push(Violation::InterpolatedString {
                    line: t.line,
                    col: t.col,
                });
                false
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
                // Every proof line must start right of the command's own
                // column (the theorem keyword, or its attribute/modifier).
                let command_col = a.tokens[c.start].col;
                let body = &a.tokens[by..=last.max(by)];
                let escaped = body
                    .windows(2)
                    .map(|w| (&w[0], &w[1]))
                    .find(|(prev, t)| t.line > prev.line && t.col <= command_col);
                if let Some((_, t)) = escaped {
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

    /// Splices `body` in place of the last theorem's proof.
    fn with_last_proof(body: &str) -> String {
        BASE.replace("  grind\n\nend", &format!("{body}\n\nend"))
    }

    #[test]
    fn interpolated_strings_cannot_hide_code() {
        // Each payload is valid Lean 4 (checked against 4.36) whose live code
        // a string-unaware lexer would swallow as string contents.
        for body in [
            "  let _ := s!\"{(sorry : String)}\"\n  grind",
            "  let _ := s!\"{ '\"' }\"; sorry -- \"\n  grind",
            "  exact dbg_trace \"{(sorry : Nat)}\"; trivial",
            "  let _ := f!\"{1}\"\n  grind",
            "  let _ := r\"{\"\n  grind",
        ] {
            let v = violations(&with_last_proof(body));
            assert!(
                v.iter()
                    .any(|v| matches!(v, Violation::InterpolatedString { .. })),
                "{body}: {v:?}"
            );
        }
        // Strings without braces lex the same either way and stay allowed.
        verify_statement_lock(
            &manifest(),
            &with_last_proof("  trace \"ok: sorry\"\n  grind"),
        )
        .unwrap();
    }

    #[test]
    fn every_core_axiom_beyond_the_standard_three_is_banned() {
        // All axioms declared in Lean 4.36's `Init` except propext,
        // Classical.choice and Quot.sound.
        for axiom in [
            "sorryAx",
            "lcProof",
            "lcCast",
            "lcErased",
            "lcUnreachable",
            "lcAny",
            "lcVoid",
            "isScalarObj",
            "Quot.lcInv",
        ] {
            let v = violations(&with_last_proof(&format!("  exact {axiom}")));
            assert!(
                v.iter()
                    .any(|v| matches!(v, Violation::BannedToken { token, .. } if token == axiom)),
                "{axiom}: {v:?}"
            );
        }
    }

    #[test]
    fn every_lean_command_keyword_ends_the_proof_body() {
        // Lean parses these as new top-level commands even when indented
        // inside a tactic block (e.g. an injected `unif_hint` or `instance`
        // changes how later statements elaborate).
        for cmd in [
            "unif_hint (n : Nat) where n =?= 2 ⊢ n =?= 2",
            "simproc evil (_) := fun _ => pure .continue",
            "grind_pattern foo => bar",
            "seal dEff",
            "unseal dEff",
            "init_quot",
            "recall dEff",
            "meta def x : Nat := 1",
            "with_weak_namespace Foo theorem x : True := trivial",
            "binder_predicate x \" > \" y:term => `($x > $y)",
            "reprove factor_pos by grind",
            "public def leak : Nat := 1",
        ] {
            let v = violations(&with_last_proof(&format!("  grind\n  {cmd}")));
            assert!(
                v.iter()
                    .any(|v| matches!(v, Violation::SkeletonChanged { .. })),
                "{cmd}: {v:?}"
            );
        }
    }

    #[test]
    fn proof_lines_must_stay_right_of_their_theorem() {
        // An indented theorem whose proof line falls back to the theorem's
        // own column (or further left) is rejected, not just column 0.
        let shifted = BASE.replace("theorem ratio_ge_one", "    theorem ratio_ge_one");
        verify_statement_lock(
            &manifest(),
            &shifted.replace("  grind\n\nend", "      grind\n\nend"),
        )
        .unwrap();
        for body in ["    grind", "  grind"] {
            let v = violations(&shifted.replace("  grind\n\nend", &format!("{body}\n\nend")));
            assert!(
                v.iter()
                    .any(|v| matches!(v, Violation::UnindentedProofLine { .. })),
                "{body:?}: {v:?}"
            );
        }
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
    fn unparenthesized_let_in_theorem_statement_is_lockable() {
        let src = r#"namespace Wireproof.LetDemo
theorem let_stmt :
    ∀ (x : Rat),
    let y := x + 1
    let z := let w := y + 1; w + 1
    x < z := by
  intro x
  grind
end Wireproof.LetDemo
"#;
        let m = build_manifest(src, "let_demo", "00").unwrap();
        verify_statement_lock(&m, src).unwrap();
        // Changing a `let` binding inside the statement still breaks the lock.
        let tampered = src.replace("let y := x + 1", "let y := x + 2");
        let v = verify_statement_lock(&m, &tampered).unwrap_err().violations;
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::StatementChanged { .. })),
            "{v:?}"
        );
        // A term proof starting with `:= let ...` is still rejected as non-tactic.
        let term_let = src.replace(":= by\n  intro x\n  grind", ":= let p := by grind; p");
        let v = verify_statement_lock(&m, &term_let).unwrap_err().violations;
        assert!(
            v.iter()
                .any(|v| matches!(v, Violation::NonTacticProof { .. })),
            "{v:?}"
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

    /// Re-derives the lock's tables from the installed toolchain so a Lean
    /// upgrade cannot silently add an unrecognised command or axiom.
    /// `WIREPROOF_LEAN_BIN` may point at a `lean` binary.
    mod live {
        use super::*;

        fn lean_list(program: &str) -> Vec<String> {
            let bin = std::env::var("WIREPROOF_LEAN_BIN").unwrap_or_else(|_| "lean".into());
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("Probe.lean");
            std::fs::write(&file, program).unwrap();
            let out = std::process::Command::new(bin).arg(&file).output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(
                out.status.success(),
                "{text}{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let list = text.trim().trim_start_matches("#[").trim_end_matches(']');
            list.split(", ")
                .map(|t| t.trim_start_matches('«').trim_end_matches('»').to_string())
                .collect()
        }

        #[test]
        #[ignore = "requires a Lean 4 toolchain"]
        fn live_command_keywords_are_complete() {
            let tokens = lean_list(
                "import Lean\nopen Lean Parser in\n#eval show CoreM Unit from do\n  \
                 let some cat := (parserExtension.getState (← getEnv)).categories.find? `command\n    \
                 | throwError \"no command category\"\n  \
                 IO.println ((cat.tables.leadingTable.toList.map (·.1.toString)).toArray.qsort (· < ·))\n",
            );
            assert!(tokens.len() > 100, "{tokens:?}");
            let missing: Vec<&String> = tokens
                .iter()
                .filter(|t| {
                    !t.starts_with('#') && !matches!(t.as_str(), "$" | "?" | "/--" | "/-!" | "@[")
                })
                .filter(|t| {
                    let word = t.trim_end_matches('%');
                    !COMMAND_KEYWORDS.contains(&word) && !MODIFIERS.contains(&word)
                })
                .collect();
            assert!(
                missing.is_empty(),
                "command keywords unknown to the lock: {missing:?}"
            );
        }

        #[test]
        #[ignore = "requires a Lean 4 toolchain"]
        fn live_nonstandard_core_axioms_are_banned() {
            let axioms = lean_list(
                "import Lean\nopen Lean in\n#eval show CoreM Unit from do\n  \
                 let env ← getEnv\n  let mut names : Array String := #[]\n  \
                 for (n, ci) in env.constants.toList do\n    \
                 if ci matches .axiomInfo .. then\n      \
                 if let some idx := env.getModuleIdxFor? n then\n        \
                 if (`Init).isPrefixOf env.header.moduleNames[idx.toNat]! then\n          \
                 names := names.push n.toString\n  \
                 IO.println (names.qsort (· < ·))\n",
            );
            assert!(axioms.iter().any(|a| a == "propext"), "{axioms:?}");
            for axiom in axioms {
                if crate::verifier::STANDARD_AXIOMS.contains(&axiom.as_str()) {
                    continue;
                }
                let tokens = lexer::lex(&format!("exact {axiom}")).unwrap();
                assert!(
                    !banned_tokens(&tokens).is_empty(),
                    "core axiom `{axiom}` is not banned"
                );
            }
        }
    }
}
