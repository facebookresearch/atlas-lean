/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.WeightedIdentity
public import MathlibExt.NumberTheory.LSeries.PrimeLog
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# The Chebyshev error transform and the zeta function

For `Re s > 1` Abel summation gives the transform of the Chebyshev function. Subtracting the
main term above two and removing the pole of zeta leaves an entire correction expressed as a
divided difference.
-/

namespace MetaMathlibExt.Robin

private theorem abel_psi {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg ArithmeticFunction.vonMangoldt zero_le_one hs
    (by
      refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Filter.Eventually.of_forall fun n => ?_)
      have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
      have hp := Chebyshev.psi_nonneg n
      simp only [Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc,
        zero_add] at h hp
      rw [Real.norm_of_nonneg hp, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact h)
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, h]
  simp [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc]

private theorem abel_cutPsi {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      s * (tailMellin cutPsi s + (2 : ℂ) ^ (1 - s) / (s - 1)) := by
  let g := fun x : ℝ => (x : ℂ) ^ (-s)
  have hi := integrable_tailMellin measurable_cutPsi (integrable_cutPsi hs) (le_refl s.re)
  have h₂ : 0 < (2 : ℝ) := by norm_num
  have hd : Set.Ioi (2 : ℝ) ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi (by norm_num)
  have hj : MeasureTheory.IntegrableOn ((Set.Ioi 2).indicator g) (Set.Ioi 1) := by
    rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.inter_eq_left.mpr hd]
    exact integrableOn_Ioi_cpow_of_lt (by simp; linarith) h₂
  have he : (∫ x in Set.Ioi (1 : ℝ), (Set.Ioi 2).indicator g x) =
      (2 : ℂ) ^ (1 - s) / (s - 1) := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hd]
    unfold g
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) h₂, show -s + 1 = 1 - s by ring,
      show 1 - s = -(s - 1) by ring, neg_div_neg_eq]
    norm_num
  rw [abel_psi hs, ← he, tailMellin, ← MeasureTheory.integral_add hi hj]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.Measure.ae_ne _ 2] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Chebyshev.psi_eq_zero_of_lt_two h, cutPsi, Set.indicator_of_notMem h.not_gt,
      Set.indicator_of_notMem h.not_gt]
    simp
  · have hn : (x : ℂ) ≠ 0 := by exact_mod_cast (h₂.trans h).ne'
    rw [cutPsi, Set.indicator_of_mem h, Set.indicator_of_mem h, show -(s + 1) = -s - 1 by ring,
      Complex.cpow_sub _ _ hn, Complex.cpow_one, Complex.ofReal_div, Complex.ofReal_sub]
    unfold g
    field_simp
    ring

/-- The entire correction `1 + s (2^(1-s)-1)/(s-1)`, with the quotient
interpreted as a derivative at one. -/
@[expose] public noncomputable def psiCorrection (s : ℂ) : ℂ :=
  1 + s * dslope (fun z : ℂ => (2 : ℂ) ^ (1 - z)) 1 s

/-- The correction for starting the error integral at two is entire. -/
public theorem analytic_psiCorrection (s : ℂ) : AnalyticAt ℂ psiCorrection s := by
  have hd : Differentiable ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) := by
    fun_prop (disch := norm_num)
  exact analyticAt_const.add (analyticAt_id.mul ((hd.analyticAt s).dslope 1))

/-- In the half-plane `Re s > 1` the negative logarithmic derivative of
`riemannZeta₁` is `s` times the truncated relative error transform plus the correction. -/
public theorem cutPsi_formula {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta₁ s = s * tailMellin cutPsi s + psiCorrection s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hs
  have hn := Nat.Primes.riemannZeta₁_ne_zero_of_one_le_re hs.le
  have hsub := sub_ne_zero.mpr h1
  have h := abel_cutPsi hs
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add h1, riemannZeta_eq_inv_sub_mul h1] at h
  rw [logDeriv_apply, psiCorrection, dslope_of_ne _ h1, slope_def_field,
    sub_self, Complex.cpow_zero]
  field_simp at h ⊢
  linear_combination h

end MetaMathlibExt.Robin
