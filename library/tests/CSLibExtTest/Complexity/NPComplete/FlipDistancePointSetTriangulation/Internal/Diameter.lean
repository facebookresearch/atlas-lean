/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Regression tests for `FlipDistancePointSetTriangulation.Internal.Diameter`: affine height
interpolation, existence of a generic strictly convex lifting, and the `n * n` flip-graph walk
bound on degenerate instances (`n = 0`, `n = 2`) and a well-formed 4-point convex square.
-/

open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter
open MetaMathlibExt.Complexity.NPComplete.ConstrainedTriangulation (point coord)
open Cslib.Algorithms.Lean.Geometry (cross)

namespace FlipDistanceDiameterTest

-- Degenerate `n = 0` instance is well-formed and has a walk of length `≤ 0`.
private abbrev inst0 : FlipDistancePointSetTriangulationInstance := (0, [], [], [], 0)

example : ∃ p : (flipGraph inst0).Walk (T₁ inst0) (T₂ inst0), p.length ≤ inst0.1 * inst0.1 := by
  have hgp : GeneralPosition (point (pointSet inst0)) := ⟨fun u => u.elim0, fun u => u.elim0⟩
  have htri : IsTriangulation inst0 (T₁ inst0) := by
    rw [isTriangulation_iff hgp]
    exact ⟨fun u => u.elim0, fun u => u.elim0⟩
  exact exists_walk_le_sq_of_triangulation hgp htri htri

-- Degenerate `n = 2` instance: `T₁ = T₂ = K₂` and diameter bound `≤ 4`.
private abbrev inst2 : FlipDistancePointSetTriangulationInstance :=
  (2, [((0, 0), (0, 0)), ((1, 0), (0, 0))], [(0, 1)], [(0, 1)], 1)

example : ∃ p : (flipGraph inst2).Walk (T₁ inst2) (T₂ inst2), p.length ≤ inst2.1 * inst2.1 := by
  have hgp : GeneralPosition (point (pointSet inst2)) := by
    refine ⟨fun u v h => ?_, fun u v w huv hvw huw => ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [point, coord] at h ⊢
    · fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at huv hvw huw
  have htri : IsTriangulation inst2 (T₁ inst2) := by
    rw [isTriangulation_iff hgp]
    refine ⟨fun u v x y _ _ hcr => ?_, fun u v huv hna => ?_⟩
    · have ⟨huv, _, hux, _, hvx, _⟩ := hcr.distinct
      fin_cases u <;> fin_cases v <;> fin_cases x <;> simp at huv hux hvx
    · exfalso; apply hna
      fin_cases u <;> fin_cases v <;>
        first | exact (huv rfl).elim | simp [T₁, Cslib.Complexity.Karp.edgeGraph]
  exact exists_walk_le_sq_of_triangulation hgp htri htri

-- Well-formed 4-point convex square `(0,0), (2,0), (2,2), (0,2)`: `exists_walk_le_sq` applies.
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

private theorem sq_crosses_imp {u v x y : Fin 4}
    (hcr : Crosses (point (pointSet sqInst)) u v x y) :
    (s(u, v) = s(0, 2) ∧ s(x, y) = s(1, 3)) ∨ (s(u, v) = s(1, 3) ∧ s(x, y) = s(0, 2)) := by
  have ⟨huv, hxy, hux, huy, hvx, hvy⟩ := hcr.distinct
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
    | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inl ⟨rfl, Sym2.eq_swap⟩
    | exact Or.inl ⟨Sym2.eq_swap, rfl⟩ | exact Or.inl ⟨Sym2.eq_swap, Sym2.eq_swap⟩
    | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, Sym2.eq_swap⟩
    | exact Or.inr ⟨Sym2.eq_swap, rfl⟩ | exact Or.inr ⟨Sym2.eq_swap, Sym2.eq_swap⟩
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

private theorem sq_T1_tri : IsTriangulation sqInst (T₁ sqInst) := by
  have hnot13 : ¬ (T₁ sqInst).Adj 1 3 := by simp [T₁, Cslib.Complexity.Karp.edgeGraph]
  have h02 : (T₁ sqInst).Adj 0 2 := by simp [T₁, Cslib.Complexity.Karp.edgeGraph]
  rw [isTriangulation_iff sq_gp]
  refine ⟨fun u v x y huv hxy hcr => ?_, fun u v huv hna => ?_⟩
  · rcases sq_crosses_imp hcr with ⟨_, h⟩ | ⟨h, _⟩ <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot13 hxy
    · exact hnot13 hxy.symm
    · exact hnot13 huv
    · exact hnot13 huv.symm
  · fin_cases u <;> fin_cases v
    all_goals
      first
      | exact (huv rfl).elim
      | exact ⟨0, 2, h02, sq_crosses_diags.symm⟩
      | exact ⟨0, 2, h02, sq_crosses_diags.symm.swap_left⟩
      | (exfalso; apply hna; simp [T₁, Cslib.Complexity.Karp.edgeGraph])

private theorem sq_T2_tri : IsTriangulation sqInst (T₂ sqInst) := by
  have hnot02 : ¬ (T₂ sqInst).Adj 0 2 := by simp [T₂, Cslib.Complexity.Karp.edgeGraph]
  have h13 : (T₂ sqInst).Adj 1 3 := by simp [T₂, Cslib.Complexity.Karp.edgeGraph]
  rw [isTriangulation_iff sq_gp]
  refine ⟨fun u v x y huv hxy hcr => ?_, fun u v huv hna => ?_⟩
  · rcases sq_crosses_imp hcr with ⟨h, _⟩ | ⟨_, h⟩ <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot02 huv
    · exact hnot02 huv.symm
    · exact hnot02 hxy
    · exact hnot02 hxy.symm
  · fin_cases u <;> fin_cases v
    all_goals
      first
      | exact (huv rfl).elim
      | exact ⟨1, 3, h13, sq_crosses_diags⟩
      | exact ⟨1, 3, h13, sq_crosses_diags.swap_left⟩
      | (exfalso; apply hna; simp [T₂, Cslib.Complexity.Karp.edgeGraph])

private theorem sq_wellFormed : WellFormed sqInst :=
  ⟨rfl, fun u v h => by fin_cases u <;> fin_cases v <;> simp [coord] at h ⊢,
    sq_gp.2, by decide, by decide, sq_T1_tri, sq_T2_tri, by decide⟩

example : ∃ p : (flipGraph sqInst).Walk (T₁ sqInst) (T₂ sqInst),
    p.length ≤ sqInst.1 * sqInst.1 :=
  exists_walk_le_sq sq_wellFormed

-- Affine height interpolation and shared-edge comparison on the 4-point square.
example :
    let h : Fin sqInst.1 → ℝ := fun v => if v = 1 ∨ v = 3 then 1 else 0
    planeHeight (point (pointSet sqInst)) h 0 2 3 (point (pointSet sqInst) 0) = h 0 ∧
    planeHeight (point (pointSet sqInst)) h 0 2 3
      ((1 - (1 / 2 : ℝ)) • point (pointSet sqInst) 0 +
        (1 / 2 : ℝ) • point (pointSet sqInst) 2) = 0 ∧
    planeHeight (point (pointSet sqInst)) h 2 0 1 (point (pointSet sqInst) 1) -
      planeHeight (point (pointSet sqInst)) h 0 2 3 (point (pointSet sqInst) 1) = 2 := by
  intro h
  have ho1 : Orient (point (pointSet sqInst)) 0 2 3 ≠ 0 := by
    norm_num [Orient, point, coord, cross]
  have ho2 : Orient (point (pointSet sqInst)) 2 0 1 ≠ 0 := by
    norm_num [Orient, point, coord, cross]
  refine ⟨planeHeight_left ho1, ?_, ?_⟩
  · rw [planeHeight_on_edge ho1 (1 / 2 : ℝ)]
    norm_num [h]
  · rw [planeHeight_sub_of_shared_edge ho1 ho2]
    norm_num [bary1, bary2, bary3, planeHeight, h, point, coord, cross]

-- Existence of a generic strictly convex height function on the 4-point square.
example : ∃ h : Fin sqInst.1 → ℝ,
    GenericHeight (point (pointSet sqInst)) h ∧
    StrictlyConvexHeight (point (pointSet sqInst)) h :=
  exists_generic_strictlyConvex_height sq_gp

end FlipDistanceDiameterTest
