/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Mul
import MathlibExt.Analysis.Convex.AffineOfConvexConcave

/-!
# Tests for affine extension from convexity and concavity
-/

open Set

/-- The affine extension of `x ↦ 2 * x + 3` on `(-2, 2)` agrees at two interior points. -/
private theorem affine_on_open_interval :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, A 0 = 3 ∧ A 1 = 5 := by
  let U := Ioo (-2 : ℝ) 2
  let f (x : ℝ) := 2 * x + 3
  have hconv : Convex ℝ U := convex_Ioo _ _
  have hzero : (0 : ℝ) ∈ U := by norm_num [U]
  have hone : (1 : ℝ) ∈ U := by norm_num [U]
  have hcomb (x y a b : ℝ) (hab : a + b = 1) :
      f (a • x + b • y) = a • f x + b • f y := by
    simp only [f, smul_eq_mul]
    linear_combination -3 * hab
  have hc : ConvexOn ℝ U f :=
    ⟨hconv, fun x _ y _ a b _ _ hab ↦ (hcomb x y a b hab).le⟩
  have hd : ConcaveOn ℝ U f :=
    ⟨hconv, fun x _ y _ a b _ _ hab ↦ (hcomb x y a b hab).ge⟩
  obtain ⟨A, hA⟩ := hc.exists_affineMap_eqOn_of_concaveOn_of_isOpen hd isOpen_Ioo
  exact ⟨A, by norm_num [← hA hzero, f], by norm_num [← hA hone, f]⟩

/-- Squaring is convex on `(-2, 2)`, and no affine map agrees with it there. -/
private theorem square_convexOn_not_exists_affineMap_eqOn_open_interval :
    ConvexOn ℝ (Ioo (-2 : ℝ) 2) (fun x ↦ x ^ 2) ∧
      ¬ ∃ A : ℝ →ᵃ[ℝ] ℝ, EqOn (fun x ↦ x ^ 2) A (Ioo (-2 : ℝ) 2) := by
  refine ⟨(show Even (2 : ℕ) by decide).convexOn_pow.subset (subset_univ _) (convex_Ioo _ _), ?_⟩
  rintro ⟨A, hA⟩
  have hleft : A (-1) = 1 := by
    simpa using (hA (show (-1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)).symm
  have hzero : A 0 = 0 := by
    simpa using (hA (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)).symm
  have hright : A 1 = 1 := by
    simpa using (hA (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)).symm
  have hmid := Convex.combo_affine_apply (f := A) (x := -1) (y := 1)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
  norm_num [smul_eq_mul, hleft, hzero, hright] at hmid
