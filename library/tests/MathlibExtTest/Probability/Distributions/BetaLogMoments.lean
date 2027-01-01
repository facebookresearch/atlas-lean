/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaLogMoments
import MathlibExt.Probability.Distributions.BetaMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the moment `E[X log X]` of the beta law

The shapes `(1, 1)` (the uniform law), `(2, 1)`, `(1, 2)` and `(3, 2)`, with values `-1/4`,
`-2/9`, `-5/18` and `-27/100`. Two values are also computed another way: `(1, 1)` from the
uniform density and `∫₀¹ x log x dx`, and `(3, 2)` by the source's route
`12 (∫₀¹ x ^ 3 log x dx - ∫₀¹ x ^ 4 log x dx)`. Also: the one-step mixture identity on the first
three values, `∫₀¹ log x dx = -1` against Mathlib's `integral_log`, tilting checked against the
mixture weight, and integrability at a non-integer shape and at natural shapes.
-/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.BetaLogMoments

/-- `H₁ = 1`, `H₂ = 3/2`, `H₃ = 11/6` and `H₅ = 137/60`, from `H_{n+1} = H_n + 1/(n+1)`. -/
lemma harmonic_values :
    (harmonic 1 : ℝ) = 1 ∧ (harmonic 2 : ℝ) = 3 / 2 ∧ (harmonic 3 : ℝ) = 11 / 6 ∧
      (harmonic 5 : ℝ) = 137 / 60 := by
  have h1 : harmonic 1 = 1 := by rw [harmonic_succ, harmonic_zero]; norm_num
  have h2 : harmonic 2 = 3 / 2 := by rw [harmonic_succ, h1]; norm_num
  have h3 : harmonic 3 = 11 / 6 := by rw [harmonic_succ, h2]; norm_num
  have h4 : harmonic 4 = 25 / 12 := by rw [harmonic_succ, h3]; norm_num
  have h5 : harmonic 5 = 137 / 60 := by rw [harmonic_succ, h4]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h5] <;> norm_num

/-- `Beta(1, 1)` is the uniform law: `E[X log X] = 1/2 · (H₁ - H₂) = -1/4`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 1 1 = -1 / 4 := by
  have h := integral_mul_log_betaMeasure_natCast (l := 1) (m := 1) one_pos one_pos
  obtain ⟨h1, h2, -, -⟩ := harmonic_values
  rw [Nat.cast_one, show 1 + 1 = 2 from rfl, h1, h2] at h
  rw [h]
  norm_num

/-- Independently of the moment theorem: `Beta(1, 1)` has density `1` on `(0, 1)`, so its
`E[X log X]` is `∫₀¹ x log x dx = -1/4`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 1 1 = -1 / 4 := by
  have hB : beta 1 1 = 1 := by simp [beta, one_add_one_eq_two]
  have hzero : ∀ x ∉ Set.Ioo (0 : ℝ) 1, betaPDFReal 1 1 x * (x * Real.log x) = 0 := by
    intro x hx
    simp [betaPDFReal, show ¬(0 < x ∧ x < 1) from hx]
  have hon : Set.EqOn (fun x => betaPDFReal 1 1 x * (x * Real.log x))
      (fun x => x ^ 1 * Real.log x) (Set.Ioo 0 1) := by
    intro x hx
    simp [betaPDFReal, show 0 < x ∧ x < 1 from hx, hB]
  rw [integral_betaMeasure one_pos one_pos, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_congr_fun measurableSet_Ioo hon, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow_mul_log_zero_one]
  norm_num

/-- `Beta(2, 1)`: `E[X log X] = 2/3 · (H₂ - H₃) = -2/9`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 2 1 = -2 / 9 := by
  have h := integral_mul_log_betaMeasure_natCast (l := 2) (m := 1) two_pos one_pos
  obtain ⟨-, h2, h3, -⟩ := harmonic_values
  rw [Nat.cast_ofNat, Nat.cast_one, show 2 + 1 = 3 from rfl, h2, h3] at h
  rw [h]
  norm_num

/-- `Beta(1, 2)`: `E[X log X] = 1/3 · (H₁ - H₃) = -5/18`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 1 2 = -5 / 18 := by
  have h := integral_mul_log_betaMeasure_natCast (l := 1) (m := 2) one_pos two_pos
  obtain ⟨h1, -, h3, -⟩ := harmonic_values
  rw [Nat.cast_one, Nat.cast_ofNat, show 1 + 2 = 3 from rfl, h1, h3] at h
  rw [h]
  norm_num

/-- `Beta(3, 2)`: `E[X log X] = 3/5 · (H₃ - H₅) = -27/100`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 3 2 = -27 / 100 := by
  have h := integral_mul_log_betaMeasure_natCast (l := 3) (m := 2) (by norm_num) two_pos
  obtain ⟨-, -, h3, h5⟩ := harmonic_values
  rw [Nat.cast_ofNat, Nat.cast_ofNat, show 3 + 2 = 5 from rfl, h3, h5] at h
  rw [h]
  norm_num

/-- The source's route for `Beta(3, 2)`: its density is `12 x ^ 2 (1 - x)` on `(0, 1)`, so
`E[X log X] = 12 θ(3, 1) = 12 (θ(3, 0) - θ(4, 0))` with `θ(s, 0) = ∫₀¹ xˢ log x dx`, which gives
`12 (-1/16 + 1/25) = -27/100`, as above. -/
example : 12 * ((∫ x in (0 : ℝ)..1, x ^ 3 * Real.log x) - ∫ x in (0 : ℝ)..1, x ^ 4 * Real.log x) =
    -27 / 100 := by
  rw [integral_pow_mul_log_zero_one, integral_pow_mul_log_zero_one]
  norm_num

/-- The mixture identity `E_{1,1} = 1/2 · E_{2,1} + 1/2 · E_{1,2}` for `X log X`; with the values
above, `-1/4 = 1/2 · (-2/9) + 1/2 · (-5/18)`. -/
example : ∫ x, x * Real.log x ∂betaMeasure 1 1 =
    1 / 2 * ∫ x, x * Real.log x ∂betaMeasure 2 1 +
      1 / 2 * ∫ x, x * Real.log x ∂betaMeasure 1 2 := by
  rw [integral_betaMeasure_eq_mix one_pos one_pos (integrable_mul_log_betaMeasure one_pos one_pos)]
  norm_num

example : (1 / 2 : ℝ) * (-2 / 9) + 1 / 2 * (-5 / 18) = -1 / 4 := by norm_num

/-- At `n = 0` the formula `∫₀¹ xⁿ log x dx = -1 / (n + 1) ^ 2` agrees with Mathlib's
`integral_log`, which gives `∫₀¹ log x dx = 1 · log 1 - 0 · log 0 - 1 + 0 = -1`. -/
example : (∫ x in (0 : ℝ)..1, x ^ 0 * Real.log x) = ∫ x in (0 : ℝ)..1, Real.log x := by
  rw [integral_pow_mul_log_zero_one, integral_log]
  norm_num

/-- Tilting `Beta(1, 1)` by `x` gives `Beta(2, 1)` with factor `B(2, 1) / B(1, 1) = 1/2`, the
weight the mixture identity gives `E_{2,1}` above. -/
example (g : ℝ → ℝ) :
    ∫ x, x ^ 1 * (1 - x) ^ 0 * g x ∂betaMeasure 1 1 = 1 / 2 * ∫ x, g x ∂betaMeasure 2 1 := by
  have hB : beta (1 + 1) 1 / beta 1 1 = 1 / 2 := by
    rw [beta_add_one_left one_pos one_pos,
      mul_div_cancel_left₀ _ (beta_pos (α := 1) (β := 1) one_pos one_pos).ne']
    norm_num
  rw [integral_pow_mul_one_sub_pow_mul_betaMeasure one_pos one_pos, Nat.cast_one, Nat.cast_zero,
    add_zero, hB, one_add_one_eq_two]

/-- Integrability holds for every positive real shape, here `Beta(1/2, 3/2)`. -/
example : Integrable (fun x => x * Real.log x) (betaMeasure (1 / 2) (3 / 2)) :=
  integrable_mul_log_betaMeasure (by norm_num) (by norm_num)

/-- In particular for natural shapes `l, m > 0`, the integrability that the moment formula
needs. -/
example {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    Integrable (fun x : ℝ => x * Real.log x) (betaMeasure l m) :=
  integrable_mul_log_betaMeasure (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr hm)

#print axioms integral_mul_log_betaMeasure_natCast
#print axioms integrable_mul_log_betaMeasure
#print axioms integral_betaMeasure_eq_mix
#print axioms integral_pow_mul_log_zero_one

end MathlibExtTest.Probability.Distributions.BetaLogMoments
