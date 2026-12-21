/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Error of the centered difference quotient

The quadratic Taylor terms at the two endpoints cancel. The intermediate value theorem
identifies the mean of the two third-derivative remainders with a third derivative at a
single interior point.

## References

* D. Levy, *Introduction to Numerical Analysis*, lecture notes (January 4, 2021),
  §5.1, formulas (5.4)–(5.5), <https://www.math.umd.edu/~dlevy/resources/notes.pdf>.
-/

open Set

namespace MetaMathlibExt

/-- For `h > 0` and a real function `f` of class `C³` on `[x - h, x + h]`, the centered
first-derivative quotient minus `deriv f x` equals `h ^ 2 / 6` times the third derivative
at some point strictly between the endpoints. -/
public theorem exists_deriv_eq_centered_difference_sub_remainder {f : ℝ → ℝ} {x h : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 3 f (Icc (x - h) (x + h))) :
    ∃ ξ ∈ Ioo (x - h) (x + h),
      deriv f x = (f (x + h) - f (x - h)) / (2 * h) - h ^ 2 / 6 * iteratedDeriv 3 f ξ := by
  have hlx : x - h < x := sub_lt_self x hh
  have hxr : x < x + h := lt_add_of_pos_right x hh
  have hfx : ContDiffAt ℝ 3 f x := hf.contDiffAt (Icc_mem_nhds_iff.mpr ⟨hlx, hxr⟩)
  -- Use the signed increment `y - x` for both Taylor expansions.
  have expand (y : ℝ) (hne : x ≠ y) (hsub : uIcc x y ⊆ Icc (x - h) (x + h)) :
      ∃ z ∈ uIoo x y, f y = f x + (y - x) * deriv f x +
        (y - x) ^ 2 / 2 * iteratedDeriv 2 f x +
        (y - x) ^ 3 / 6 * iteratedDeriv 3 f z := by
    have hfy : ContDiffOn ℝ 3 f (uIcc x y) := hf.mono hsub
    have hu := uniqueDiffOn_uIcc hne
    have hd := hfy.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hu
    obtain ⟨z, hz, hrem⟩ := taylor_mean_remainder_lagrange hne hfy.of_succ
      (hd.mono Ioo_subset_Icc_self)
    have h₁ : iteratedDerivWithin 1 f (uIcc x y) x = deriv f x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hfx.of_le (by norm_num)) left_mem_uIcc,
        iteratedDeriv_one]
    have h₂ : iteratedDerivWithin 2 f (uIcc x y) x = iteratedDeriv 2 f x :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hfx.of_le (by norm_num)) left_mem_uIcc
    have h₃ : iteratedDerivWithin 3 f (uIcc x y) z = iteratedDeriv 3 f z :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hfy.contDiffAt (Icc_mem_nhds_iff.mpr hz))
        (Ioo_subset_Icc_self hz)
    refine ⟨z, hz, ?_⟩
    norm_num [taylorWithinEval_succ, h₁, h₂, h₃, smul_eq_mul, Nat.factorial] at hrem
    linear_combination hrem
  have hleft : uIcc x (x - h) ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_ge hlx.le]
    exact Icc_subset_Icc_right hxr.le
  have hright : uIcc x (x + h) ⊆ Icc (x - h) (x + h) := by
    rw [uIcc_of_le hxr.le]
    exact Icc_subset_Icc_left hlx.le
  obtain ⟨l, hl, hfl⟩ := expand (x - h) hlx.ne' hleft
  obtain ⟨r, hr, hfr⟩ := expand (x + h) hxr.ne hright
  rw [uIoo_of_ge hlx.le] at hl
  rw [uIoo_of_le hxr.le] at hr
  -- Even the endpoints of `[l, r]` are interior to the original interval.
  have hsub : Icc l r ⊆ Ioo (x - h) (x + h) :=
    fun _ hz ↦ ⟨hl.1.trans_le hz.1, hz.2.trans_lt hr.2⟩
  have hcont : ContinuousOn (iteratedDeriv 3 f) (Icc l r) := by
    have hu := uniqueDiffOn_Icc (hlx.trans hxr)
    refine ((hf.continuousOn_iteratedDerivWithin (m := 3) le_rfl hu).mono
      (hsub.trans Ioo_subset_Icc_self)).congr ?_
    intro z hz
    exact (iteratedDerivWithin_eq_iteratedDeriv hu
      (hf.contDiffAt (Icc_mem_nhds_iff.mpr (hsub hz))) (Ioo_subset_Icc_self (hsub hz))).symm
  let m := (iteratedDeriv 3 f l + iteratedDeriv 3 f r) / 2
  have hlr : l < r := hl.2.trans hr.1
  have hm : m ∈ iteratedDeriv 3 f '' Icc l r := by
    rcases le_total (iteratedDeriv 3 f l) (iteratedDeriv 3 f r) with h | h
    · apply intermediate_value_Icc hlr.le hcont
      constructor <;> dsimp only [m] <;> linarith
    · apply intermediate_value_Icc' hlr.le hcont
      constructor <;> dsimp only [m] <;> linarith
  obtain ⟨ξ, hξ, hξm⟩ := hm
  refine ⟨ξ, hsub hξ, ?_⟩
  rw [hξm, eq_sub_iff_add_eq]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hh.ne')).2
  rw [hfr, hfl]
  dsimp only [m]
  ring

/-- If `|iteratedDeriv 3 f y| ≤ M` throughout `(x - h, x + h)`, the absolute error of
the centered first-derivative quotient for a real `C³` function on `[x - h, x + h]`
is at most `h ^ 2 / 6 * M` for `h > 0`. -/
public theorem abs_centered_difference_sub_deriv_le {f : ℝ → ℝ} {x h M : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 3 f (Icc (x - h) (x + h)))
    (hM : ∀ y ∈ Ioo (x - h) (x + h), |iteratedDeriv 3 f y| ≤ M) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ h ^ 2 / 6 * M := by
  obtain ⟨ξ, hξ, heq⟩ := exists_deriv_eq_centered_difference_sub_remainder hh hf
  have herr : (f (x + h) - f (x - h)) / (2 * h) - deriv f x = h ^ 2 / 6 * iteratedDeriv 3 f ξ := by
    rw [heq, sub_sub_cancel]
  have hnonneg : 0 ≤ h ^ 2 / 6 := div_nonneg (sq_nonneg h) (by norm_num)
  rw [herr, abs_mul, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (hM ξ hξ) hnonneg

end MetaMathlibExt
