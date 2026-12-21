/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.NewtonGaussLine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Geometry

-- The transversal through (2,0) and (0,3) meets the third side at (4,-3), outside
-- the reference triangle. This exercises signed affine coordinates, not just segments.
example : Collinear ℝ ({((2 : ℝ), -(3 / 2)), (1 / 2, 3 / 2), (1, 1 / 2)} : Set (ℝ × ℝ)) := by
  let A : ℝ × ℝ := (0, 0)
  let B : ℝ × ℝ := (1, 0)
  let C : ℝ × ℝ := (0, 1)
  let X : ℝ × ℝ := (2, 0)
  let Y : ℝ × ℝ := (0, 3)
  let Z : ℝ × ℝ := (4, -3)
  have hC : C ∉ affineSpan ℝ ({A, B} : Set (ℝ × ℝ)) := by
    intro h
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have hh := congrArg Prod.snd hs
    norm_num [AffineMap.lineMap_apply_module, A, B, C] at hh
  have hab : A ≠ B := by
    intro h
    have hh := congrArg Prod.fst h
    norm_num [A, B] at hh
  have hABC : AffineIndependent ℝ ![A, B, C] :=
    affineIndependent_of_ne_of_mem_of_mem_of_notMem hab
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hC
  have hd : Function.Injective (![A, B, C, X, Y, Z] : Fin 6 → ℝ × ℝ) := by
    intro i j h
    have hh := congrArg (fun p : ℝ × ℝ => p.1 + 10 * p.2) h
    fin_cases i <;> fin_cases j <;> norm_num [A, B, C, X, Y, Z] at *
  have hX : X ∈ affineSpan ℝ ({A, B} : Set (ℝ × ℝ)) := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨2, ?_⟩
    ext <;> norm_num [AffineMap.lineMap_apply_module, A, B, X]
  have hY : Y ∈ affineSpan ℝ ({A, C} : Set (ℝ × ℝ)) := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨3, ?_⟩
    ext <;> norm_num [AffineMap.lineMap_apply_module, A, C, Y]
  have hZ : Z ∈ affineSpan ℝ ({B, C} : Set (ℝ × ℝ)) := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-3, ?_⟩
    ext <;> norm_num [AffineMap.lineMap_apply_module, B, C, Z]
  have hXYZ : Z ∈ affineSpan ℝ ({X, Y} : Set (ℝ × ℝ)) := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-1, ?_⟩
    ext <;> norm_num [AffineMap.lineMap_apply_module, X, Y, Z]
  have h := (newton_gauss_line_of_incidence hABC hd hX hY hZ hXYZ).2.2.2
  have h₁ : midpoint ℝ A Z = (2, -(3 / 2)) := by
    ext <;> norm_num [midpoint_eq_smul_add, invOf_eq_inv, A, Z]
  have h₂ : midpoint ℝ B Y = (1 / 2, 3 / 2) := by
    ext <;> norm_num [midpoint_eq_smul_add, invOf_eq_inv, B, Y]
  have h₃ : midpoint ℝ X C = (1, 1 / 2) := by
    ext <;> norm_num [midpoint_eq_smul_add, invOf_eq_inv, X, C]
  rw [h₁, h₂, h₃] at h
  exact h
