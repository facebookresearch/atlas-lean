/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.AnneTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped EuclideanSpace

namespace MathlibExt.Geometry

open EuclideanGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private lemma midpoint_mem_hull {S : Set Plane} {U V : Plane} (hU : U ∈ S) (hV : V ∈ S) :
    midpoint ℝ U V ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).midpoint_mem (subset_convexHull ℝ S hU) (subset_convexHull ℝ S hV)

-- A diagonal midpoint belongs to the hull and to the midpoint line.
example {A B C D X : Plane} (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D) :
    let M := midpoint ℝ A C
    |orientedTriangleArea M A B| + |orientedTriangleArea M C D| =
      |orientedTriangleArea M B C| + |orientedTriangleArea M D A| := by
  intro M
  have hM : M ∈ convexHull ℝ ({A, B, C, D} : Set Plane) :=
    midpoint_mem_hull (U := A) (V := C) (by simp) (by simp)
  apply (anne_theorem hAC hBD hM).mpr
  right
  simpa only [AffineMap.lineMap_apply_zero] using
    (AffineMap.lineMap_mem_affineSpan_pair (0 : ℝ) M (midpoint ℝ B D))

-- A side midpoint is a boundary test: if it is off the midpoint line, the sums differ.
example {A B C D X : Plane} (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hMN : midpoint ℝ A C ≠ midpoint ℝ B D)
    (hOff : midpoint ℝ A B ∉ affineSpan ℝ ({midpoint ℝ A C, midpoint ℝ B D} : Set Plane)) :
    let P := midpoint ℝ A B
    |orientedTriangleArea P A B| + |orientedTriangleArea P C D| ≠
      |orientedTriangleArea P B C| + |orientedTriangleArea P D A| := by
  intro P hArea
  have hP : P ∈ convexHull ℝ ({A, B, C, D} : Set Plane) :=
    midpoint_mem_hull (U := A) (V := B) (by simp) (by simp)
  exact hOff (((anne_theorem hAC hBD hP).mp hArea).resolve_left hMN)

-- Coincident midpoints give equality at every hull point, with no line membership required.
example {A B C D X P : Plane} (hAC : Sbtw ℝ A X C) (hBD : Sbtw ℝ B X D)
    (hP : P ∈ convexHull ℝ {A, B, C, D}) (hMN : midpoint ℝ A C = midpoint ℝ B D) :
    |orientedTriangleArea P A B| + |orientedTriangleArea P C D| =
      |orientedTriangleArea P B C| + |orientedTriangleArea P D A| :=
  (anne_theorem hAC hBD hP).mpr (Or.inl hMN)

-- A concrete trapezoid: the midpoints of the diagonals have height 1, but the bottom side has
-- height 0. At its midpoint the two alternating area sums are therefore unequal.
private noncomputable def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

example :
    let A := xy (-2) 0
    let B := xy 2 0
    let C := xy 1 2
    let D := xy (-1) 2
    let P := midpoint ℝ A B
    |orientedTriangleArea P A B| + |orientedTriangleArea P C D| ≠
      |orientedTriangleArea P B C| + |orientedTriangleArea P D A| := by
  intro A B C D P
  let X := xy 0 (4 / 3)
  have hACline : AffineMap.lineMap A C (2 / 3 : ℝ) = X := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [A, C, X, xy, AffineMap.lineMap_apply_module', PiLp.toLp_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  have hBDline : AffineMap.lineMap B D (2 / 3 : ℝ) = X := by
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [B, D, X, xy, AffineMap.lineMap_apply_module', PiLp.toLp_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  have hAC : Sbtw ℝ A X C := by
    rw [← hACline, sbtw_lineMap_iff]
    constructor
    · intro h
      have h₀ := congrArg (fun Q : Plane => Q 0) h
      norm_num [A, C, xy, PiLp.toLp_apply] at h₀
    · norm_num
  have hBD : Sbtw ℝ B X D := by
    rw [← hBDline, sbtw_lineMap_iff]
    constructor
    · intro h
      have h₀ := congrArg (fun Q : Plane => Q 0) h
      norm_num [B, D, xy, PiLp.toLp_apply] at h₀
    · norm_num
  have hP : P ∈ convexHull ℝ ({A, B, C, D} : Set Plane) :=
    midpoint_mem_hull (U := A) (V := B) (by simp) (by simp)
  let M := midpoint ℝ A C
  let N := midpoint ℝ B D
  have hMN : M ≠ N := by
    intro h
    have h₀ := congrArg (fun Q : Plane => Q 0) h
    norm_num [M, N, A, B, C, D, xy, midpoint_eq_smul_add, invOf_eq_inv,
      PiLp.smul_apply, PiLp.add_apply, PiLp.toLp_apply] at h₀
  have hM : M 1 = 1 := by
    norm_num [M, A, C, xy, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply,
      PiLp.add_apply, PiLp.toLp_apply]
  have hN : N 1 = 1 := by
    norm_num [N, B, D, xy, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply,
      PiLp.add_apply, PiLp.toLp_apply]
  have h₀ : P 1 = 0 := by
    norm_num [P, A, B, xy, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply,
      PiLp.add_apply, PiLp.toLp_apply]
  intro hArea
  have hOn : P ∈ affineSpan ℝ ({M, N} : Set Plane) :=
    ((anne_theorem hAC hBD hP).mp hArea).resolve_left hMN
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hOn
  have h₁ := congrArg (fun Q : Plane => Q 1) hr
  simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    hM, hN, h₀] at h₁

end MathlibExt.Geometry
