//! # wireproof-lean
//!
//! Formal verification kernel for `wireproof`:
//!
//! * [`emit`]: deterministic Lean 4 module generation from a composition,
//!   plus its [`StatementLockManifest`];
//! * [`statement_lock`]: the comment/string-aware statement lock and
//!   banned-token guard (**hard security boundary**);
//! * [`verifier`]: the [`LeanVerifier`] trait, a `lean` / `lake env lean`
//!   subprocess driver with a `#print axioms` audit, and a mock;
//! * [`repair`]: the bounded proof-repair loop that may only rewrite tactic
//!   bodies.
//!
//! The target is core Lean 4 (no Mathlib): scalars are `Rat`, proofs default
//! to `grind`.

pub mod emit;
pub mod lexer;
pub mod repair;
pub mod statement_lock;
pub mod verifier;

pub use emit::{DEFAULT_PROOF, EmitError, EmittedLean, emit_lean};
pub use repair::{
    AttemptOutcome, RepairAttempt, RepairConfig, RepairOutcome, RepairResult, RepairTrace,
    repair_proofs,
};
pub use statement_lock::{
    BANNED_TOKENS, LockViolation, LockedSource, StatementLockManifest, Violation, build_manifest,
    verify_statement_lock,
};
pub use verifier::{
    LeanError, LeanVerifier, MockLeanVerifier, MockOutcome, STANDARD_AXIOMS, SubprocessLeanVerifier,
};
