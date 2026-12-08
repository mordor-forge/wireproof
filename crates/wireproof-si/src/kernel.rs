//! Scalar exponent kernels, with machine-checked Anneal contracts.
//!
//! Each kernel widens its `i8` operands to `i16`, where the exact result
//! always fits (`|a ± b| ≤ 256`, `|a · b| ≤ 16384`), so it never wraps. The
//! `wrapping_*` form compiles to the same code in every build profile, with no
//! overflow check that could panic.
//!
//! The `anneal::spec` attributes are the contracts. No build sets
//! `cfg(anneal)`, so they compile to nothing; `anneal-spec-lower` turns them
//! into `../anneal/Spec.lean`, and `cargo anneal verify --request
//! crates/wireproof-si/anneal/request.json` checks `../anneal/Proof.lean`
//! against the MIR of this file. `total` means every call returns: no panic,
//! no abort, no divergence. `ensures` gives the exact integer result.
//!
//! Keep this file self-contained (no `use`, no `crate::` paths) and limited
//! to scalar integer code: no structs, tuples, `Option`, references or panics.

/// Exact sum `a + b` of two exponents.
#[cfg_attr(anneal, anneal::spec(total, ensures(|ret| math(ret) == math(a) + math(b))))]
pub fn exp_add(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_add(b as i16)
}

/// Exact difference `a - b` of two exponents.
#[cfg_attr(anneal, anneal::spec(total, ensures(|ret| math(ret) == math(a) - math(b))))]
pub fn exp_sub(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_sub(b as i16)
}

/// Exact product `a · b` of an exponent and an integer power.
#[cfg_attr(anneal, anneal::spec(total, ensures(|ret| math(ret) == math(a) * math(b))))]
pub fn exp_mul(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_mul(b as i16)
}
