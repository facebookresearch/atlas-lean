/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Regression tests for `FlipDistancePointSetTriangulation.Internal.Geometry`: collinearity via cross
product, barycentric interior membership, empty triangles and convex-quadrilateral edge flip on a
4-point square, a non-convex 4-point dart whose unique triangulation is `K₄`, and degenerate
instances with fewer than 3 points.
-/

open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
open MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation (point coord)
open Cslib.Algorithms.Lean.Geometry (cross)

namespace FlipDistanceGeometryTest

-- Collinearity test matches vanishing cross product.
example : Collinear ℝ ({((0 : ℝ), (0 : ℝ)), (1, 1), (2, 2)} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_cross_eq_zero]; norm_num [cross]

example : ¬ Collinear ℝ ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_cross_eq_zero]; norm_num [cross]

-- Barycentric coordinates of `(1, 1)` inside triangle `(0, 0), (3, 0), (0, 3)`.
example : ((1 : ℝ), (1 : ℝ)) ∈
    interior (convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (3, 0), (0, 3)} : Set (ℝ × ℝ))) := by
  have h : cross (((3 : ℝ), (0 : ℝ)) - (0, 0)) (((0 : ℝ), (3 : ℝ)) - (0, 0)) ≠ 0 := by
    norm_num [cross]
  rw [(mem_triangle_iff_bary h).2]
  norm_num [bary1, bary2, bary3, cross]

-- Degenerate `n = 0` and `n = 2` point sets in general position.
private abbrev inst0 : FlipDistancePointSetTriangulationInstance := (0, [], [], [], 1)
example : GeneralPosition (point (pointSet inst0)) :=
  ⟨fun u => u.elim0, fun u => u.elim0⟩

private abbrev inst2 : FlipDistancePointSetTriangulationInstance :=
  (2, [((0, 0), (0, 0)), ((1, 0), (0, 0))], [(0, 1)], [(0, 1)], 1)

example : GeneralPosition (point (pointSet inst2)) := by
  refine ⟨fun u v h => ?_, fun u v w huv hvw huw => ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · simp [point, coord] at h
    · simp [point, coord] at h
    · rfl
  · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at huv hvw huw

-- Strictly convex square `(0,0), (2,0), (2,2), (0,2)`: diagonal flip between `0-2` and `1-3`.
private abbrev sqInst : FlipDistancePointSetTriangulationInstance :=
  (4, [((0, 0), (0, 0)), ((2, 0), (0, 0)), ((2, 0), (2, 0)), ((0, 0), (2, 0))],
    [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)],
    [(0, 1), (1, 2), (2, 3), (3, 0), (1, 3)], 1)

private theorem sq_gp : GeneralPosition (point (pointSet sqInst)) := by
  refine ⟨fun u v h => ?_, fun u v w huv hvw huw => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [point, coord] at h ⊢
  · rw [collinear_iff_cross_eq_zero]
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact (huv rfl).elim | exact (hvw rfl).elim | exact (huw rfl).elim |
        norm_num [point, coord, cross]

private theorem sq_crosses_diags : Crosses (point (pointSet sqInst)) 0 2 1 3 := by
  refine ⟨Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
    norm_num [Orient, point, coord, cross]

-- Only the diagonal pair `{0, 2}` and `{1, 3}` crosses in the square.
private theorem sq_crosses_imp {u v x y : Fin 4}
    (hcr : Crosses (point (pointSet sqInst)) u v x y) :
    s(u, v) = s(1, 3) ∨ s(x, y) = s(1, 3) := by
  have ⟨huv, hxy, hux, huy, hvx, hvy⟩ := hcr.distinct
  -- The remaining two disjoint matchings are `({0,1}, {2,3})` and `({0,3}, {1,2})`; neither crosses.
  have hnot0123 : ¬ Crosses (point (pointSet sqInst)) 0 1 2 3 := by
    rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · norm_num [Orient, point, coord, cross] at h2
    · norm_num [Orient, point, coord, cross] at h1
  have hnot0312 : ¬ Crosses (point (pointSet sqInst)) 0 3 1 2 := by
    rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · norm_num [Orient, point, coord, cross] at h1
    · norm_num [Orient, point, coord, cross] at h2
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
    first
    | exact (huv rfl).elim | exact (hxy rfl).elim
    | exact (hux rfl).elim | exact (huy rfl).elim
    | exact (hvx rfl).elim | exact (hvy rfl).elim
    | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
    | exact Or.inr rfl | exact Or.inr Sym2.eq_swap
    | exact (hnot0123 hcr).elim | exact (hnot0123 hcr.swap_left).elim
    | exact (hnot0123 hcr.swap_right).elim | exact (hnot0123 hcr.swap_left.swap_right).elim
    | exact (hnot0123 hcr.symm).elim | exact (hnot0123 hcr.symm.swap_left).elim
    | exact (hnot0123 hcr.symm.swap_right).elim
    | exact (hnot0123 hcr.symm.swap_left.swap_right).elim
    | exact (hnot0312 hcr).elim | exact (hnot0312 hcr.swap_left).elim
    | exact (hnot0312 hcr.swap_right).elim | exact (hnot0312 hcr.swap_left.swap_right).elim
    | exact (hnot0312 hcr.symm).elim | exact (hnot0312 hcr.symm.swap_left).elim
    | exact (hnot0312 hcr.symm.swap_right).elim
    | exact (hnot0312 hcr.symm.swap_left.swap_right).elim

private theorem sq_T1_not_13 : ¬ (T₁ sqInst).Adj 1 3 := by
  simp [T₁, Cslib.Complexity.Karp.edgeGraph]

private theorem sq_T1_tri : IsTriangulation sqInst (T₁ sqInst) := by
  rw [isTriangulation_iff sq_gp]
  refine ⟨fun u v x y huv hxy hcr => ?_, fun u v huv hna => ?_⟩
  · rcases sq_crosses_imp hcr with h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sq_T1_not_13 huv
    · exact sq_T1_not_13 huv.symm
    · exact sq_T1_not_13 hxy
    · exact sq_T1_not_13 hxy.symm
  · have h02 : (T₁ sqInst).Adj 0 2 := by simp [T₁, Cslib.Complexity.Karp.edgeGraph]
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact (huv rfl).elim
      | exact ⟨0, 2, h02, sq_crosses_diags.symm⟩
      | exact ⟨0, 2, h02, sq_crosses_diags.symm.swap_left⟩
      | (exfalso; apply hna; simp [T₁, Cslib.Complexity.Karp.edgeGraph])

private theorem sq_empty_023 : EmptyTri (point (pointSet sqInst)) (T₁ sqInst) 0 2 3 := by
  refine ⟨by norm_num [Orient, point, coord, cross],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph], fun w hw => ?_⟩
  have ho : cross (point (pointSet sqInst) 2 - point (pointSet sqInst) 0)
      (point (pointSet sqInst) 3 - point (pointSet sqInst) 0) ≠ 0 := by
    norm_num [point, coord, cross]
  rw [(mem_triangle_iff_bary ho).2] at hw
  fin_cases w <;> norm_num [bary1, bary2, bary3, point, coord, cross] at hw

private theorem sq_empty_201 : EmptyTri (point (pointSet sqInst)) (T₁ sqInst) 2 0 1 := by
  refine ⟨by norm_num [Orient, point, coord, cross],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph],
    by simp [T₁, Cslib.Complexity.Karp.edgeGraph], fun w hw => ?_⟩
  have ho : cross (point (pointSet sqInst) 0 - point (pointSet sqInst) 2)
      (point (pointSet sqInst) 1 - point (pointSet sqInst) 2) ≠ 0 := by
    norm_num [point, coord, cross]
  rw [(mem_triangle_iff_bary ho).2] at hw
  fin_cases w <;> norm_num [bary1, bary2, bary3, point, coord, cross] at hw

-- Flipping diagonal `0-2` to `3-1` gives an edge in `flipGraph sqInst` reaching `T₂ sqInst`.
example : (flipGraph sqInst).Adj (T₁ sqInst) (T₂ sqInst) := by
  have hadj := flip_adj_flipGraph sq_gp sq_T1_tri sq_empty_023 sq_empty_201
    sq_crosses_diags.swap_right
  have heq : flipEdge (T₁ sqInst) 0 2 3 1 = T₂ sqInst := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [flipEdge, T₁, T₂, Cslib.Complexity.Karp.edgeGraph]
  exact heq ▸ hadj

-- Non-convex 4-point dart `(0,0), (3,0), (0,3), (1,1)`: complete graph `K₄` is a triangulation.
private abbrev dartInst : FlipDistancePointSetTriangulationInstance :=
  (4, [((0, 0), (0, 0)), ((3, 0), (0, 0)), ((0, 0), (3, 0)), ((1, 0), (1, 0))],
    [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)],
    [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)], 1)

private theorem dart_gp : GeneralPosition (point (pointSet dartInst)) := by
  refine ⟨fun u v h => ?_, fun u v w huv hvw huw => ?_⟩
  · fin_cases u <;> fin_cases v <;> simp [point, coord] at h ⊢
  · rw [collinear_iff_cross_eq_zero]
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact (huv rfl).elim | exact (hvw rfl).elim | exact (huw rfl).elim |
        norm_num [point, coord, cross]

example : IsTriangulation dartInst (T₁ dartInst) := by
  rw [isTriangulation_iff dart_gp]
  have h0123 : ¬ Crosses (point (pointSet dartInst)) 0 1 2 3 := by
    rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · norm_num [Orient, point, coord, cross] at h2
    · norm_num [Orient, point, coord, cross] at h1
  have h0213 : ¬ Crosses (point (pointSet dartInst)) 0 2 1 3 := by
    rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · norm_num [Orient, point, coord, cross] at h1
    · norm_num [Orient, point, coord, cross] at h2
  have h0312 : ¬ Crosses (point (pointSet dartInst)) 0 3 1 2 := by
    rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, _⟩
    · norm_num [Orient, point, coord, cross] at h2
    · norm_num [Orient, point, coord, cross] at h1
  refine ⟨fun u v x y _ _ hcr => ?_, fun u v huv hna => ?_⟩
  · have ⟨huv, hxy, hux, huy, hvx, hvy⟩ := hcr.distinct
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;>
      first
      | exact (huv rfl).elim | exact (hxy rfl).elim
      | exact (hux rfl).elim | exact (huy rfl).elim
      | exact (hvx rfl).elim | exact (hvy rfl).elim
      | exact h0123 hcr | exact h0123 hcr.swap_left
      | exact h0123 hcr.swap_right | exact h0123 hcr.swap_left.swap_right
      | exact h0123 hcr.symm | exact h0123 hcr.symm.swap_left
      | exact h0123 hcr.symm.swap_right | exact h0123 hcr.symm.swap_left.swap_right
      | exact h0213 hcr | exact h0213 hcr.swap_left
      | exact h0213 hcr.swap_right | exact h0213 hcr.swap_left.swap_right
      | exact h0213 hcr.symm | exact h0213 hcr.symm.swap_left
      | exact h0213 hcr.symm.swap_right | exact h0213 hcr.symm.swap_left.swap_right
      | exact h0312 hcr | exact h0312 hcr.swap_left
      | exact h0312 hcr.swap_right | exact h0312 hcr.swap_left.swap_right
      | exact h0312 hcr.symm | exact h0312 hcr.symm.swap_left
      | exact h0312 hcr.symm.swap_right | exact h0312 hcr.symm.swap_left.swap_right
  · exfalso; apply hna
    fin_cases u <;> fin_cases v <;>
      first | exact (huv rfl).elim | simp [T₁, Cslib.Complexity.Karp.edgeGraph]

end FlipDistanceGeometryTest
