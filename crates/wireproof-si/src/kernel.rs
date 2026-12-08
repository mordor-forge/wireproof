//! Scalar exponent kernels.
//!
//! Each kernel widens its `i8` operands to `i16`, where the exact result
//! always fits (`|a ± b| ≤ 256`, `|a · b| ≤ 16384`), so it never wraps. The
//! `wrapping_*` form compiles to the same code in every build profile, with no
//! overflow check that could panic.
//!
//! Keep this file self-contained (no `use`, no `crate::` paths) and limited
//! to scalar integer code: no structs, tuples, `Option`, references or panics.

/// Exact sum `a + b` of two exponents.
///
/// Contract: for every `a, b: i8`, it returns the `i16` whose value is the
/// integer `a + b`, without wrapping or panicking.
pub fn exp_add(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_add(b as i16)
}

/// Exact difference `a - b` of two exponents.
///
/// Contract: for every `a, b: i8`, it returns the `i16` whose value is the
/// integer `a - b`, without wrapping or panicking.
pub fn exp_sub(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_sub(b as i16)
}

/// Exact product `a · b` of an exponent and an integer power.
///
/// Contract: for every `a, b: i8`, it returns the `i16` whose value is the
/// integer `a · b`, without wrapping or panicking.
pub fn exp_mul(a: i8, b: i8) -> i16 {
    (a as i16).wrapping_mul(b as i16)
}
