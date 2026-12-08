//! Physical dimensions as exact integer exponents over the seven SI base units.
//!
//! The exponent algebra itself lives in [`wireproof_si`] (pure and
//! dependency-free); [`Dimension`] adds the optional custom tag and the
//! serialized shape.

use std::fmt;

use serde::{Deserialize, Serialize};
pub use wireproof_si::SiExponents;

/// Errors raised by dimensional algebra.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DimensionError {
    /// An exponent left the `i8` range.
    #[error("dimension exponent overflow while computing {op}")]
    ExponentOverflow {
        /// Operation that overflowed (`mul`, `div`, `pow`).
        op: &'static str,
    },
    /// Custom (non-SI) dimensions only combine with dimensionless quantities.
    #[error("cannot combine custom dimension `{custom}` with `{other}` under {op}")]
    CustomAlgebra {
        /// Operation attempted.
        op: &'static str,
        /// Custom tag involved.
        custom: String,
        /// Display form of the other operand.
        other: String,
    },
}

fn is_zero(v: &i8) -> bool {
    *v == 0
}

/// A physical dimension: integer exponents of the SI base quantities plus an
/// optional custom tag for quantity kinds outside the SI system (currency,
/// information, "count of widgets", ...).
///
/// Two dimensions are compatible iff all seven exponents and the custom tag are
/// equal. Zero exponents are omitted when serialized, so a hand-written port can
/// say `{"mass": 1, "length": -1, "time": -2}` for pressure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Dimension {
    /// Mass (kg).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub mass: i8,
    /// Length (m).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub length: i8,
    /// Time (s).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub time: i8,
    /// Electric current (A).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub current: i8,
    /// Thermodynamic temperature (K).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub temperature: i8,
    /// Amount of substance (mol).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub amount: i8,
    /// Luminous intensity (cd).
    #[serde(default, skip_serializing_if = "is_zero")]
    pub luminosity: i8,
    /// Optional non-SI quantity kind.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub custom: Option<String>,
}

impl Dimension {
    /// Builds a dimension from SI exponents `[M, L, T, I, Θ, N, J]`.
    pub const fn si(exponents: [i8; 7]) -> Self {
        Self::from_si(SiExponents::new(exponents))
    }

    /// The SI dimension (no custom tag) with exponents `si`.
    pub const fn from_si(si: SiExponents) -> Self {
        let SiExponents {
            mass,
            length,
            time,
            current,
            temperature,
            amount,
            luminosity,
        } = si;
        Self {
            mass,
            length,
            time,
            current,
            temperature,
            amount,
            luminosity,
            custom: None,
        }
    }

    /// The seven SI exponents (the custom tag is not part of them).
    pub const fn si_exponents(&self) -> SiExponents {
        SiExponents {
            mass: self.mass,
            length: self.length,
            time: self.time,
            current: self.current,
            temperature: self.temperature,
            amount: self.amount,
            luminosity: self.luminosity,
        }
    }

    fn exponents(&self) -> [i8; 7] {
        self.si_exponents().to_array()
    }

    /// Pure number (strain, ratios, ...).
    pub const fn dimensionless() -> Self {
        Self::si([0; 7])
    }
    /// Mass, kg.
    pub const fn mass() -> Self {
        Self::si([1, 0, 0, 0, 0, 0, 0])
    }
    /// Length, m.
    pub const fn length() -> Self {
        Self::si([0, 1, 0, 0, 0, 0, 0])
    }
    /// Time, s.
    pub const fn time() -> Self {
        Self::si([0, 0, 1, 0, 0, 0, 0])
    }
    /// Electric current, A.
    pub const fn current() -> Self {
        Self::si([0, 0, 0, 1, 0, 0, 0])
    }
    /// Thermodynamic temperature (or temperature difference), K.
    pub const fn temperature() -> Self {
        Self::si([0, 0, 0, 0, 1, 0, 0])
    }
    /// Amount of substance, mol.
    pub const fn amount() -> Self {
        Self::si([0, 0, 0, 0, 0, 1, 0])
    }
    /// Luminous intensity, cd.
    pub const fn luminosity() -> Self {
        Self::si([0, 0, 0, 0, 0, 0, 1])
    }
    /// Area, m².
    pub const fn area() -> Self {
        Self::si([0, 2, 0, 0, 0, 0, 0])
    }
    /// Volume, m³.
    pub const fn volume() -> Self {
        Self::si([0, 3, 0, 0, 0, 0, 0])
    }
    /// Velocity, m·s⁻¹.
    pub const fn velocity() -> Self {
        Self::si([0, 1, -1, 0, 0, 0, 0])
    }
    /// Acceleration, m·s⁻².
    pub const fn acceleration() -> Self {
        Self::si([0, 1, -2, 0, 0, 0, 0])
    }
    /// Force, N = kg·m·s⁻².
    pub const fn force() -> Self {
        Self::si([1, 1, -2, 0, 0, 0, 0])
    }
    /// Pressure / stress / elastic modulus, Pa = kg·m⁻¹·s⁻².
    pub const fn pressure() -> Self {
        Self::si([1, -1, -2, 0, 0, 0, 0])
    }
    /// Energy, J = kg·m²·s⁻².
    pub const fn energy() -> Self {
        Self::si([1, 2, -2, 0, 0, 0, 0])
    }
    /// Power, W = kg·m²·s⁻³.
    pub const fn power() -> Self {
        Self::si([1, 2, -3, 0, 0, 0, 0])
    }
    /// Density, kg·m⁻³.
    pub const fn density() -> Self {
        Self::si([1, -3, 0, 0, 0, 0, 0])
    }
    /// Heat flux, W·m⁻² = kg·s⁻³.
    pub const fn heat_flux() -> Self {
        Self::si([1, 0, -3, 0, 0, 0, 0])
    }
    /// Thermal conductivity, W·m⁻¹·K⁻¹ = kg·m·s⁻³·K⁻¹.
    pub const fn thermal_conductivity() -> Self {
        Self::si([1, 1, -3, 0, -1, 0, 0])
    }
    /// Linear thermal expansion coefficient, K⁻¹.
    pub const fn thermal_expansion_coefficient() -> Self {
        Self::si([0, 0, 0, 0, -1, 0, 0])
    }
    /// Second moment of area, m⁴.
    pub const fn second_moment_of_area() -> Self {
        Self::si([0, 4, 0, 0, 0, 0, 0])
    }
    /// Flexural rigidity E·I, N·m² = kg·m³·s⁻².
    pub const fn flexural_rigidity() -> Self {
        Self::si([1, 3, -2, 0, 0, 0, 0])
    }
    /// Electric potential, V = kg·m²·s⁻³·A⁻¹.
    pub const fn voltage() -> Self {
        Self::si([1, 2, -3, -1, 0, 0, 0])
    }
    /// Electric resistance, Ω = kg·m²·s⁻³·A⁻².
    pub const fn resistance() -> Self {
        Self::si([1, 2, -3, -2, 0, 0, 0])
    }
    /// A non-SI quantity kind identified by `name`.
    pub fn custom(name: impl Into<String>) -> Self {
        Self {
            custom: Some(name.into()),
            ..Self::dimensionless()
        }
    }

    /// True when every SI exponent is zero and no custom tag is present.
    pub fn is_dimensionless(&self) -> bool {
        self.custom.is_none() && self.si_exponents().is_dimensionless()
    }

    /// Dimensional compatibility: exact equality of exponents and custom tag.
    pub fn is_compatible(&self, other: &Dimension) -> bool {
        self.si_exponents().is_compatible(other.si_exponents()) && self.custom == other.custom
    }

    fn combine(
        &self,
        rhs: &Dimension,
        op: &'static str,
        f: fn(SiExponents, SiExponents) -> Option<SiExponents>,
    ) -> Result<Dimension, DimensionError> {
        let custom = match (&self.custom, &rhs.custom) {
            (None, None) => None,
            (Some(c), None) | (None, Some(c)) => {
                let other = if self.custom.is_some() { rhs } else { self };
                if !other.is_dimensionless() {
                    return Err(DimensionError::CustomAlgebra {
                        op,
                        custom: c.clone(),
                        other: other.to_string(),
                    });
                }
                Some(c.clone())
            }
            (Some(a), Some(_)) => {
                return Err(DimensionError::CustomAlgebra {
                    op,
                    custom: a.clone(),
                    other: rhs.to_string(),
                });
            }
        };
        let si = f(self.si_exponents(), rhs.si_exponents())
            .ok_or(DimensionError::ExponentOverflow { op })?;
        let mut dim = Dimension::from_si(si);
        if op == "div" && self.custom.is_none() && custom.is_some() {
            // dimensionless / custom = custom⁻¹: not representable as a tag.
            return Err(DimensionError::CustomAlgebra {
                op,
                custom: custom.unwrap_or_default(),
                other: self.to_string(),
            });
        }
        dim.custom = custom;
        Ok(dim)
    }

    /// Checked product `self · rhs`.
    pub fn mul(&self, rhs: &Dimension) -> Result<Dimension, DimensionError> {
        self.combine(rhs, "mul", SiExponents::mul)
    }

    /// Checked quotient `self / rhs`.
    pub fn div(&self, rhs: &Dimension) -> Result<Dimension, DimensionError> {
        self.combine(rhs, "div", SiExponents::div)
    }

    /// Checked integer power `self^n`.
    pub fn pow(&self, n: i8) -> Result<Dimension, DimensionError> {
        if let Some(c) = &self.custom {
            return match n {
                0 => Ok(Dimension::dimensionless()),
                1 => Ok(self.clone()),
                _ => Err(DimensionError::CustomAlgebra {
                    op: "pow",
                    custom: c.clone(),
                    other: format!("exponent {n}"),
                }),
            };
        }
        self.si_exponents()
            .pow(n)
            .map(Dimension::from_si)
            .ok_or(DimensionError::ExponentOverflow { op: "pow" })
    }

    /// Checked reciprocal `self⁻¹`.
    pub fn recip(&self) -> Result<Dimension, DimensionError> {
        self.pow(-1)
    }
}

impl fmt::Display for Dimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        const SYMBOLS: [&str; 7] = ["kg", "m", "s", "A", "K", "mol", "cd"];
        let mut parts = Vec::new();
        for (sym, e) in SYMBOLS.iter().zip(self.exponents()) {
            match e {
                0 => {}
                1 => parts.push((*sym).to_string()),
                e => parts.push(format!("{sym}^{e}")),
            }
        }
        if let Some(c) = &self.custom {
            parts.push(format!("[{c}]"));
        }
        if parts.is_empty() {
            f.write_str("1")
        } else {
            f.write_str(&parts.join("·"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derived_units_compose() {
        // F = m·a
        assert_eq!(
            Dimension::mass().mul(&Dimension::acceleration()).unwrap(),
            Dimension::force()
        );
        // D = E·I
        assert_eq!(
            Dimension::pressure()
                .mul(&Dimension::second_moment_of_area())
                .unwrap(),
            Dimension::flexural_rigidity()
        );
        // δ = F L³ / D  → length
        let num = Dimension::force()
            .mul(&Dimension::length().pow(3).unwrap())
            .unwrap();
        assert_eq!(
            num.div(&Dimension::flexural_rigidity()).unwrap(),
            Dimension::length()
        );
        // ε = α ΔT → dimensionless
        assert!(
            Dimension::thermal_expansion_coefficient()
                .mul(&Dimension::temperature())
                .unwrap()
                .is_dimensionless()
        );
        // k = q / (dT/dx)
        let grad = Dimension::temperature().div(&Dimension::length()).unwrap();
        assert_eq!(
            Dimension::heat_flux().div(&grad).unwrap(),
            Dimension::thermal_conductivity()
        );
        // V = I R
        assert_eq!(
            Dimension::current().mul(&Dimension::resistance()).unwrap(),
            Dimension::voltage()
        );
    }

    #[test]
    fn mismatch_is_rejected() {
        assert!(!Dimension::force().is_compatible(&Dimension::pressure()));
        assert!(!Dimension::length().is_compatible(&Dimension::dimensionless()));
        assert!(!Dimension::custom("usd").is_compatible(&Dimension::custom("eur")));
        assert!(!Dimension::custom("usd").is_compatible(&Dimension::dimensionless()));
        assert!(Dimension::force().is_compatible(&Dimension::force()));
    }

    #[test]
    fn overflow_is_checked() {
        let big = Dimension::si([100, 0, 0, 0, 0, 0, 0]);
        assert_eq!(
            big.mul(&big),
            Err(DimensionError::ExponentOverflow { op: "mul" })
        );
        assert_eq!(
            big.pow(2),
            Err(DimensionError::ExponentOverflow { op: "pow" })
        );
        let small = Dimension::si([-100, 0, 0, 0, 0, 0, 0]);
        assert!(small.div(&big).is_err());
        assert!(Dimension::si([i8::MIN, 0, 0, 0, 0, 0, 0]).recip().is_err());
    }

    /// The delegation to `wireproof_si` keeps the original `i8::checked_*`
    /// semantics on every exponent pair.
    #[test]
    fn si_delegation_keeps_checked_semantics() {
        let at = |e: i8| Dimension::si([0, 0, 0, e, 0, 0, 0]);
        let overflow = |op| DimensionError::ExponentOverflow { op };
        for a in i8::MIN..=i8::MAX {
            for b in i8::MIN..=i8::MAX {
                assert_eq!(
                    at(a).mul(&at(b)),
                    a.checked_add(b).map(at).ok_or(overflow("mul"))
                );
                assert_eq!(
                    at(a).div(&at(b)),
                    a.checked_sub(b).map(at).ok_or(overflow("div"))
                );
                assert_eq!(
                    at(a).pow(b),
                    a.checked_mul(b).map(at).ok_or(overflow("pow"))
                );
            }
        }
        let d = Dimension::thermal_conductivity();
        assert_eq!(Dimension::from_si(d.si_exponents()), d);
        assert_eq!(d.si_exponents().to_array(), [1, 1, -3, 0, -1, 0, 0]);
    }

    #[test]
    fn custom_dimensions_only_scale_by_numbers() {
        let usd = Dimension::custom("usd");
        assert_eq!(usd.mul(&Dimension::dimensionless()).unwrap(), usd);
        assert_eq!(usd.div(&Dimension::dimensionless()).unwrap(), usd);
        assert!(usd.mul(&Dimension::length()).is_err());
        assert!(usd.mul(&usd).is_err());
        assert!(Dimension::dimensionless().div(&usd).is_err());
        assert!(usd.pow(2).is_err());
        assert_eq!(usd.pow(0).unwrap(), Dimension::dimensionless());
    }

    #[test]
    fn display_and_serde_roundtrip() {
        assert_eq!(Dimension::flexural_rigidity().to_string(), "kg·m^3·s^-2");
        assert_eq!(Dimension::dimensionless().to_string(), "1");
        let json = serde_json::to_string(&Dimension::pressure()).unwrap();
        assert_eq!(json, r#"{"mass":1,"length":-1,"time":-2}"#);
        let back: Dimension = serde_json::from_str(&json).unwrap();
        assert_eq!(back, Dimension::pressure());
        let empty: Dimension = serde_json::from_str("{}").unwrap();
        assert!(empty.is_dimensionless());
        assert!(serde_json::from_str::<Dimension>(r#"{"lenght":1}"#).is_err());
    }
}
