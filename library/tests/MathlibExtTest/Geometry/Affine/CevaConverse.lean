/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Affine.CevaConverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Affine BigOperators

namespace MathlibExtTest.CevaConverse

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- Equal weights give the common point of the three medians. -/
example (t : Affine.Triangle ℝ P) :
    ∃ q : P, ∀ i : Fin 3, q ∈ line[ℝ, t.points i,
      AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)] := by
  apply Affine.Triangle.exists_mem_cevians_of_weights t (fun _ => 1 / 2) (fun _ => 1)
  · intro i
    norm_num
  · norm_num [Fin.sum_univ_three]

/-- Zero total weight gives the parallel case, with two chosen points outside their side
segments. The parameters `1/2`, `2` and `-1` give signed ratios `1`, `-2` and `-1/2`. -/
private theorem exterior_parallel (t : Affine.Triangle ℝ P) :
    let r : Fin 3 → ℝ := ![1 / 2, 2, -1]
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    Pairwise (fun i j => (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
  apply Affine.Triangle.pairwise_parallel_cevians_of_weights t ![1 / 2, 2, -1] ![4, -2, -2]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]
  · intro i
    fin_cases i
    · change ((-2 : ℝ) + -2) * (1 / 2) = -2
      norm_num
    · change ((-2 : ℝ) + 4) * 2 = 4
      norm_num
    · change ((4 : ℝ) + -2) * -1 = -2
      norm_num
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_succ]

/-- In the exterior-point example, the parallel cevians are actually disjoint. -/
example (t : Affine.Triangle ℝ P) :
    let r : Fin 3 → ℝ := ![1 / 2, 2, -1]
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    Pairwise (fun i j => Disjoint (line[ℝ, t.points i, d i] : Set P)
      (line[ℝ, t.points j, d j] : Set P)) := by
  apply Affine.Triangle.pairwise_disjoint_cevians_of_parallel t ![1 / 2, 2, -1]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_succ]
  · exact exterior_parallel t

/-- With the opposite side point given as a midpoint, its two directed displacements agree.
This exercises the point-and-vector form of the public theorem. -/
example (t : Affine.Triangle ℝ P) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)
    (∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i]) ∨
      Pairwise (fun i j => (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
  let d (i : Fin 3) := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)
  apply Affine.Triangle.ceva_converse_of_signed_ratios t d (fun _ => 1)
  · intro i
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · intro i h
    have hi : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have h' := AffineMap.lineMap_injective ℝ (t.independent.injective.ne hi)
      (h.trans (AffineMap.lineMap_apply_one _ _).symm)
    norm_num at h'
  · intro i
    simp only [d, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap, one_smul]
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h]
  · simp

/-- The affine combination of the vertices with equal weights lies on the line from each
vertex to the midpoint of the opposite side. -/
example (t : Affine.Triangle ℝ P) (i : Fin 3) :
    Finset.univ.affineCombination ℝ t.points (fun _ => (1 / 3 : ℝ)) ∈ line[ℝ, t.points i,
      AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)] :=
  Affine.Triangle.affineCombination_mem_line_lineMap t _ _ i
    (by norm_num [Fin.sum_univ_three]) (by norm_num)

end MathlibExtTest.CevaConverse
