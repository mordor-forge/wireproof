//! Pure SI exponent algebra: the seven base-quantity exponents of a physical
//! dimension and the checked operations on them.
//!
//! The crate has no dependencies, no `unsafe`, no allocation and no pointers.
//! Every operation is built on three scalar kernels ([`exp_add`],
//! [`exp_sub`], [`exp_mul`]). They compute in `i16`, so the result is exact
//! and they cannot panic in any build profile; Anneal proves both for their
//! compiled MIR (contracts in `src/kernel.rs`, proof in `anneal/`). The
//! checked operations then narrow each exponent back to `i8` and return
//! `None` when one leaves that range. Exhaustive tests cover kernels and
//! narrowing for every `i8` pair.

#![no_std]
#![forbid(unsafe_code)]

mod kernel;

pub use kernel::{exp_add, exp_mul, exp_sub};

/// Integer exponents of the seven SI base quantities.
///
/// `[M, L, T, I, Θ, N, J]` = kg, m, s, A, K, mol, cd. Two dimensions are
/// compatible iff all seven exponents are equal.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct SiExponents {
    /// Mass (kg).
    pub mass: i8,
    /// Length (m).
    pub length: i8,
    /// Time (s).
    pub time: i8,
    /// Electric current (A).
    pub current: i8,
    /// Thermodynamic temperature (K).
    pub temperature: i8,
    /// Amount of substance (mol).
    pub amount: i8,
    /// Luminous intensity (cd).
    pub luminosity: i8,
}

/// `x` as an `i8`, or `None` when it is out of range.
const fn narrow(x: i16) -> Option<i8> {
    if x >= i8::MIN as i16 && x <= i8::MAX as i16 {
        Some(x as i8)
    } else {
        None
    }
}

impl SiExponents {
    /// Builds the exponents from `[M, L, T, I, Θ, N, J]`.
    pub const fn new(exponents: [i8; 7]) -> Self {
        let [mass, length, time, current, temperature, amount, luminosity] = exponents;
        Self {
            mass,
            length,
            time,
            current,
            temperature,
            amount,
            luminosity,
        }
    }

    /// The exponents as `[M, L, T, I, Θ, N, J]`.
    pub const fn to_array(self) -> [i8; 7] {
        [
            self.mass,
            self.length,
            self.time,
            self.current,
            self.temperature,
            self.amount,
            self.luminosity,
        ]
    }

    /// All exponents zero: a pure number.
    pub const fn dimensionless() -> Self {
        Self::new([0; 7])
    }

    /// True when every exponent is zero.
    pub const fn is_dimensionless(self) -> bool {
        self.is_compatible(Self::dimensionless())
    }

    /// Dimensional compatibility: all seven exponents are equal.
    pub const fn is_compatible(self, other: Self) -> bool {
        self.mass == other.mass
            && self.length == other.length
            && self.time == other.time
            && self.current == other.current
            && self.temperature == other.temperature
            && self.amount == other.amount
            && self.luminosity == other.luminosity
    }

    /// Applies an exact kernel exponent-wise; `None` if any result leaves `i8`.
    fn zip_with(self, rhs: Self, kernel: fn(i8, i8) -> i16) -> Option<Self> {
        let mut out = [0i8; 7];
        let pairs = self.to_array().into_iter().zip(rhs.to_array());
        for (slot, (a, b)) in out.iter_mut().zip(pairs) {
            *slot = narrow(kernel(a, b))?;
        }
        Some(Self::new(out))
    }

    /// Checked product `self · rhs`: exponents add.
    #[allow(
        clippy::should_implement_trait,
        reason = "checked: returns `None` on overflow, so it cannot be `ops::Mul`"
    )]
    pub fn mul(self, rhs: Self) -> Option<Self> {
        self.zip_with(rhs, exp_add)
    }

    /// Checked quotient `self / rhs`: exponents subtract.
    #[allow(
        clippy::should_implement_trait,
        reason = "checked: returns `None` on overflow, so it cannot be `ops::Div`"
    )]
    pub fn div(self, rhs: Self) -> Option<Self> {
        self.zip_with(rhs, exp_sub)
    }

    /// Checked integer power `self^n`: exponents scale by `n`.
    pub fn pow(self, n: i8) -> Option<Self> {
        self.zip_with(Self::new([n; 7]), exp_mul)
    }

    /// Checked reciprocal `self⁻¹`, i.e. `self^-1`.
    pub fn recip(self) -> Option<Self> {
        self.pow(-1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: core::ops::RangeInclusive<i8> = i8::MIN..=i8::MAX;

    fn one(e: i8) -> SiExponents {
        SiExponents::new([e, 0, 0, 0, 0, 0, 0])
    }

    /// The kernels are exact for every operand pair.
    #[test]
    fn kernels_are_exact_on_every_pair() {
        for a in ALL {
            for b in ALL {
                let (x, y) = (i32::from(a), i32::from(b));
                assert_eq!(i32::from(exp_add(a, b)), x + y);
                assert_eq!(i32::from(exp_sub(a, b)), x - y);
                assert_eq!(i32::from(exp_mul(a, b)), x * y);
            }
        }
    }

    /// Narrowing: a checked operation succeeds iff the exact result fits `i8`,
    /// and then equals it. Exponents are independent, so one field suffices.
    #[test]
    fn checked_operations_match_i8_checked_arithmetic() {
        for a in ALL {
            for b in ALL {
                assert_eq!(one(a).mul(one(b)), a.checked_add(b).map(one));
                assert_eq!(one(a).div(one(b)), a.checked_sub(b).map(one));
                assert_eq!(one(a).pow(b), a.checked_mul(b).map(one));
            }
            assert_eq!(one(a).recip(), a.checked_neg().map(one));
        }
    }

    #[test]
    fn algebraic_laws() {
        let unit = SiExponents::dimensionless();
        let force = SiExponents::new([1, 1, -2, 0, 0, 0, 0]);
        let pressure = SiExponents::new([1, -1, -2, 0, 0, 0, 0]);
        for x in [unit, force, pressure, one(i8::MAX), one(i8::MIN)] {
            // Identity.
            assert_eq!(x.mul(unit), Some(x));
            assert_eq!(x.div(unit), Some(x));
            assert_eq!(x.pow(1), Some(x));
            assert_eq!(x.pow(0), Some(unit));
            assert!(x.is_compatible(x));
            for y in [unit, force, pressure] {
                // Commutativity.
                assert_eq!(x.mul(y), y.mul(x));
                // Inverse: (x · y) / y = x and x / y = x · y⁻¹ when defined.
                if let Some(xy) = x.mul(y) {
                    assert_eq!(xy.div(y), Some(x));
                }
                if let Some(inv) = y.recip() {
                    assert_eq!(x.div(y), x.mul(inv));
                }
            }
        }
        assert_eq!(force.div(force), Some(unit));
        assert!(force.div(force).is_some_and(SiExponents::is_dimensionless));
        assert!(!force.is_compatible(pressure));
        assert_eq!(one(i8::MIN).recip(), None);
    }

    #[test]
    fn array_round_trip() {
        let e = [1, -1, -2, 3, -4, 5, -6];
        assert_eq!(SiExponents::new(e).to_array(), e);
        assert_eq!(SiExponents::default(), SiExponents::dimensionless());
    }
}
