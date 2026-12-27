/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Orbital angular momentum and mean motion

For a circular orbit the scalar orbital angular momentum determines the mean motion.

## i. Overview

Write `J` for the magnitude of orbital angular momentum, `n` for mean motion
and `h` for the mass-dependent coefficient `tidalH`. At zero eccentricity,
`n J³ = h³`. Positivity determines the sign when taking square roots.

## ii. Key results

- `tidalH_cube` expresses the coefficient cubed without fractional exponents.
- `circular_motion` gives both `n = h³ / J³` and `h n^(−1/3) = J`.

## iii. Table of contents

- A. Orbital scale and mass coefficient
- B. Circular motion

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (pp. 167–168, (2.2), (2.7)–(2.8))][hut1980tidal]
  gives the orbital momentum and the normalized relation with mean motion. We derive
  the identities with the gravitational constant and both masses explicit.
- Mathlib, `Analysis.SpecialFunctions.Pow.Real`, for multiplication of real exponents.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

noncomputable section

/-! ## A. Orbital scale and mass coefficient -/

/-- Scalar coefficient of the orbit normal in the orbital angular momentum.

Source: [P. Hut, *Stability of Tidal Equilibrium* (p. 167, (2.1)–(2.2))][hut1980tidal]. -/
@[expose] public def orbitalScale (G m₁ m₂ : ℝ) (x : TidalState) : ℝ :=
  m₁ * m₂ / (m₁ + m₂) * Real.sqrt (G * (m₁ + m₂) * x.2.2.2.1 * (1 - x.2.2.2.2 ^ 2))

/-- The mass coefficient is positive for positive masses and gravitational constant. -/
public lemma tidalH_pos {G m₁ m₂ : ℝ} (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < tidalH G m₁ m₂ :=
  mul_pos (div_pos (mul_pos hm₁ hm₂) (add_pos hm₁ hm₂))
    (Real.rpow_pos_of_pos (mul_pos hG (add_pos hm₁ hm₂)) _)

/-- For positive masses and gravitational constant, the cube of the orbital
coefficient is μ³(GM)², where μ is the reduced mass and M the total mass. -/
public lemma tidalH_cube {G m₁ m₂ : ℝ} (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    tidalH G m₁ m₂ ^ 3 =
      (m₁ * m₂ / (m₁ + m₂)) ^ 3 * (G * (m₁ + m₂)) ^ 2 := by
  rw [tidalH, mul_pow, ← Real.rpow_mul_natCast (mul_pos hG (add_pos hm₁ hm₂)).le,
    show (2 : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]

/-! ## B. Circular motion -/

/-- For an admissible circular state with positive masses and gravitational constant,
the mean motion is the cube of the ratio of the orbital coefficient to the orbital
angular momentum. Equivalently, the orbital angular momentum is the coefficient
times the inverse cube root of the mean motion.

Source: [P. Hut, *Stability of Tidal Equilibrium* (pp. 167–168, (2.2), (2.7)–(2.8))][hut1980tidal].
The identities below follow by eliminating the semi-major axis. -/
public lemma circular_motion {G m₁ m₂ : ℝ} {x : TidalState}
    (hG : 0 < G) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx : TidalAdmissible x)
    (he : x.2.2.2.2 = 0) :
    meanMotion (G * (m₁ + m₂)) x.2.2.2.1 = tidalH G m₁ m₂ ^ 3 / orbitalScale G m₁ m₂ x ^ 3 ∧
      tidalH G m₁ m₂ * meanMotion (G * (m₁ + m₂)) x.2.2.2.1 ^ (-(1 : ℝ) / 3) =
        orbitalScale G m₁ m₂ x := by
  have hK := mul_pos hG (add_pos hm₁ hm₂)
  have hμ := div_pos (mul_pos hm₁ hm₂) (add_pos hm₁ hm₂)
  have hh := tidalH_pos hG hm₁ hm₂
  have hn : 0 < meanMotion (G * (m₁ + m₂)) x.2.2.2.1 :=
    Real.sqrt_pos.mpr (div_pos hK (pow_pos hx.1 _))
  have hJ : 0 < orbitalScale G m₁ m₂ x := by
    rw [orbitalScale, he, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one]
    exact mul_pos hμ (Real.sqrt_pos.mpr (mul_pos hK hx.1))
  have hnJ : meanMotion (G * (m₁ + m₂)) x.2.2.2.1 =
      tidalH G m₁ m₂ ^ 3 / orbitalScale G m₁ m₂ x ^ 3 := by
    apply (eq_div_iff (pow_pos hJ 3).ne').mpr
    apply (pow_left_inj₀ (mul_pos hn (pow_pos hJ 3)).le (pow_pos hh 3).le
      (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul (orbitalScale G m₁ m₂ x), mul_comm (3 : ℕ) 2,
      pow_mul (orbitalScale G m₁ m₂ x), tidalH_cube hG hm₁ hm₂, meanMotion,
      Real.sq_sqrt (div_pos hK (pow_pos hx.1 3)).le, orbitalScale, he,
      zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one, mul_pow _ _ 2,
      Real.sq_sqrt (mul_pos hK hx.1).le]
    have ha := hx.1
    field_simp
  refine ⟨hnJ, ?_⟩
  rw [hnJ, ← div_pow, ← Real.rpow_natCast_mul (div_pos hh hJ).le,
    show (↑(3 : ℕ) : ℝ) * (-(1 : ℝ) / 3) = -1 by norm_num, Real.rpow_neg_one, inv_div]
  field_simp

end

end PhyslibExt.EarthScience.TidalEquilibrium
