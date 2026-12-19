/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.AntitoneJensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Tests for Jensen's inequality for convex antitone functions on `(0, b]`: for `x ↦ x⁻¹` on
`(0, 2]` along the path `t ↦ 1 + t` on `[0, 1]` (time average `3 / 2`) it gives
`(3 / 2)⁻¹ ≤ log 2`, and for a constant path it is an equality. -/

@[expose] public section

open Set MeasureTheory Real

namespace MathlibExtTest.Analysis.Convex.AntitoneJensen

open MetaMathlibExt.ConvexAntitone

private theorem convexOn_inv_Ioc : ConvexOn ℝ (Ioc 0 2) fun x : ℝ => x⁻¹ := by
  have h := (convexOn_zpow (𝕜 := ℝ) (-1)).subset Ioc_subset_Ioi_self (convex_Ioc 0 2)
  simpa only [zpow_neg, zpow_one] using h

private theorem antitoneOn_inv_Ioc : AntitoneOn (fun x : ℝ => x⁻¹) (Ioc 0 2) :=
  fun _ hx _ _ hxy => inv_anti₀ hx.1 hxy

/-- The time average of `t ↦ 1 + t` over `[0, 1]` is `3 / 2`. -/
private theorem integral_one_add : ∫ t in (0 : ℝ)..1, (1 + t) = 3 / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id]
  norm_num

/-- `∫₀¹ (1 + t)⁻¹ dt = log 2`. -/
private theorem integral_inv_one_add : ∫ t in (0 : ℝ)..1, (1 + t)⁻¹ = log 2 := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) 1,
    integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

/-- **Jensen's inequality for the reciprocal along a linear path.** For `f x = x⁻¹` on `(0, 2]`
and `R t = 1 + t` on `[0, 1]`, `mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc` gives
`(3 / 2)⁻¹ ≤ log 2`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, proof of
Proposition 1 (Jensen's inequality for the time average). -/
theorem inv_three_halves_le_log_two : (3 / 2 : ℝ)⁻¹ ≤ log 2 := by
  have hfi : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.add continuousOn_id).inv₀ fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have := ht.1
    change 1 + t ≠ 0
    linarith
  have h := mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc (f := fun x : ℝ => x⁻¹)
    (R := fun t => 1 + t) (b := 2) (T := 1) one_pos convexOn_inv_Ioc antitoneOn_inv_Ioc
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ((by fun_prop : Continuous fun t : ℝ => 1 + t).intervalIntegrable 0 1) hfi
  rw [integral_one_add, integral_inv_one_add] at h
  simpa using h

/-- A constant path in `(0, b]` gives equality in Jensen's inequality: here `T = 3`, `R ≡ 1 / 2`
and `f = x⁻¹`, with both sides equal to `6`. -/
example : (3 : ℝ) * ((∫ _ in (0 : ℝ)..3, (1 / 2 : ℝ)) / 3)⁻¹ = ∫ _ in (0 : ℝ)..3, (1 / 2 : ℝ)⁻¹ ∧
    (∫ _ in (0 : ℝ)..3, (1 / 2 : ℝ)⁻¹) = 6 := by
  norm_num

/-- **Jensen's inequality over a horizon of length two.** For `f x = x⁻¹` on `(0, 3]` and
`R t = 1 + t` on `[0, 2]` (time average `2`), the theorem gives `2 · 2⁻¹ ≤ log 3`; with `T = 2`
both the factor `T` and the division by `T` matter. -/
example : (2 : ℝ) * 2⁻¹ ≤ log 3 := by
  have hconv : ConvexOn ℝ (Ioc 0 3) fun x : ℝ => x⁻¹ := by
    have h := (convexOn_zpow (𝕜 := ℝ) (-1)).subset Ioc_subset_Ioi_self (convex_Ioc 0 3)
    simpa only [zpow_neg, zpow_one] using h
  have hfi : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.add continuousOn_id).inv₀ fun t ht => ?_
    rw [uIcc_of_le zero_le_two] at ht
    have := ht.1
    change 1 + t ≠ 0
    linarith
  have h := mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc (f := fun x : ℝ => x⁻¹)
    (R := fun t => 1 + t) (b := 3) (T := 2) two_pos hconv
    (fun _ hx _ _ hxy => inv_anti₀ hx.1 hxy) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ((by fun_prop : Continuous fun t : ℝ => 1 + t).intervalIntegrable 0 2) hfi
  have h1 : ∫ t in (0 : ℝ)..2, (1 + t) = 4 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id]
    norm_num
  have h2 : ∫ t in (0 : ℝ)..2, (1 + t)⁻¹ = log 3 := by
    rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) 1,
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [h1, h2] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.Analysis.Convex.AntitoneJensen
