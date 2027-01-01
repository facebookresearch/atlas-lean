/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseen.VanBeek.Symmetrization
public import MathlibExt.Probability.BerryEsseen.VanBeek.Smoothing
import MathlibExt.Probability.BerryEsseen.VanBeek.Remainders
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds at a single frequency

For standardized input the two characteristic functions have identical
constant, linear, and quadratic Taylor terms. Bound the remaining
terms at a single frequency, then use the product formula to compare
powers. A second estimate only uses decay of the two moduli.
-/

public section

namespace BerryEsseen.VanBeek

open MeasureTheory ProbabilityTheory BerryEsseenModel Filter
open scoped Real

variable {μ : Measure ℝ}

private theorem input_remainder (h : IsStandardizedLaw μ) (u : ℝ) :
    ‖charFun μ u - 1 + (u : ℂ) ^ 2 / 2‖ ≤ |u| ^ 3 / 6 * thirdMoment μ := by
  let := h.probability
  let z (x : ℝ) : ℂ := u * (x : ℂ) * Complex.I
  have h₂ : MemLp id 2 μ := h.third_moment.mono_exponent (by norm_num)
  have hi : Integrable (fun x : ℝ => x) μ := h₂.integrable (by norm_num)
  have hi₂ : Integrable (fun x => x ^ 2) μ := h₂.integrable_sq
  have he : Integrable (fun x => Complex.exp (z x)) μ := by
    refine Integrable.of_bound (by unfold z; fun_prop) 1 ?_
    exact Eventually.of_forall fun x => by simp [z, Complex.norm_exp]
  have hz : Integrable z μ := (hi.ofReal.const_mul (u : ℂ)).mul_const _
  have hq : Integrable (fun x : ℝ => (u : ℂ) ^ 2 / 2 * ↑(x ^ 2 : ℝ)) μ :=
    hi₂.ofReal.const_mul _
  have ha := (he.sub' (integrable_const 1)).sub' hz
  have hn := norm_integral_le_of_norm_le (f := fun x =>
      Complex.exp (z x) - 1 - z x + (u : ℂ) ^ 2 / 2 * ↑(x ^ 2 : ℝ))
    ((thirdMoment_integrable h).const_mul (|u| ^ 3 / 6)) (Eventually.of_forall fun x => by
      have h₀ : (z x).re ≤ 0 := by simp [z]
      rw [show Complex.exp (z x) - 1 - z x + (u : ℂ) ^ 2 / 2 * ↑(x ^ 2 : ℝ) =
        Complex.exp (z x) - 1 - z x - z x ^ 2 / 2 by
          rw [show z x ^ 2 = -((u : ℂ) ^ 2 * x ^ 2) by simp [z, mul_pow, Complex.I_sq]]
          push_cast; ring]
      refine (exp_cubic h₀).trans_eq ?_
      simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      ring)
  rw [integral_add ha hq, integral_sub (he.sub' (integrable_const _)) hz,
    integral_sub he (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_complex_ofReal, second_moment h, Complex.ofReal_one, mul_one,
    integral_const_mul] at hn
  have hz₀ : (∫ x, z x ∂μ) = 0 := by
    unfold z
    rw [integral_mul_const, integral_const_mul, integral_complex_ofReal, h.mean_zero]
    simp
  rw [hz₀, sub_zero] at hn
  rw [charFun_apply_real]
  exact hn

/-- For a standardized law and any real `u` the characteristic function
error is at most `|u|³ β / 6 + u⁴/8`, where `β` is the third absolute
moment. This uses `charFun_gaussianReal` and the two Taylor remainders. -/
theorem char_error_le (h : IsStandardizedLaw μ) (u : ℝ) :
    charError μ u ≤ |u| ^ 3 / 6 * thirdMoment μ + u ^ 4 / 8 := by
  have hg : charFun (gaussianReal 0 1) u = Complex.exp (-(u : ℂ) ^ 2 / 2) := by
    simp [charFun_gaussianReal, neg_div]
  rw [charError, hg]
  simpa only [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using
    norm_sub_le_of_le (input_remainder h u) (gaussian_quartic u)

/-- At a nonnegative frequency `u` with `βu = 5s/2` for a standardized
law of third absolute moment `β`, the characteristic function modulus
is at most `exp(-u²(1-s)/2)`. -/
theorem char_decay (h : IsStandardizedLaw μ) {u s : ℝ} (hu : 0 ≤ u)
    (he : thirdMoment μ * u = 5 * s / 2) :
    ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2) * (1 - s) / 2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _), ← Real.exp_add]
  refine (char_sq_le h u).trans (le_trans ?_ (Real.add_one_le_exp _))
  rw [abs_of_nonneg hu]
  linarith [congrArg (fun a => a * u ^ 2) he]

/-- The standard Gaussian characteristic function has modulus
`exp(-u²/2)` at every real frequency `u`, by `charFun_gaussianReal`
and `Complex.norm_exp`. -/
theorem norm_char_gaussian (u : ℝ) :
    ‖charFun (gaussianReal 0 1) u‖ = Real.exp (-(u ^ 2) / 2) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  simp [neg_div, ← Complex.ofReal_pow]

private theorem diff_powers {a b : ℂ} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * c ^ (n - 1) * ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (c ^ (n - 1)) ?_).trans_eq (by
    rw [nsmul_eq_mul, Finset.card_range])
  intro i hi
  rw [norm_mul, norm_pow, norm_pow]
  have hi' := Finset.mem_range.mp hi
  have hc : 0 ≤ c := (norm_nonneg a).trans ha
  calc
    _ ≤ c ^ i * c ^ (n - 1 - i) := by gcongr
    _ = _ := by rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]

/-- For standardized input, positive sample size `n`, and frequency
`t`, let `u = t/√n`. If both input and Gaussian characteristic functions
at `u` have modulus at most `c`, the normalized sum's error at `t` is
at most `n c^(n-1)` times the original error at `u`. -/
theorem char_error_pow (h : IsStandardizedLaw μ) {n : ℕ+} {t u c : ℝ}
    (hu : u = t / √(n.val : ℝ)) (ha : ‖charFun μ u‖ ≤ c)
    (hb : ‖charFun (gaussianReal 0 1) u‖ ≤ c) :
    charError (normalizedLaw μ n) t ≤ n.val * c ^ (n.val - 1) * charError μ u := by
  have hn : 0 < (n.val : ℝ) := by exact_mod_cast n.property
  have he : charFun (gaussianReal 0 1) t = (charFun (gaussianReal 0 1) u) ^ n.val := by
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
    have hsq : (↑(√(n.val : ℝ)) : ℂ) ^ 2 = n.val := by exact_mod_cast Real.sq_sqrt hn.le
    have hn' : (n.val : ℂ) ≠ 0 := by exact_mod_cast n.property.ne'
    simp only [hu, Complex.ofReal_div, div_pow, hsq, Complex.ofReal_zero,
      NNReal.coe_one, Complex.ofReal_one, mul_zero, zero_mul, one_mul, zero_sub]
    congr 1
    field_simp
  rw [charError, char_sum h, ← hu, he]
  exact diff_powers ha hb _

end BerryEsseen.VanBeek
