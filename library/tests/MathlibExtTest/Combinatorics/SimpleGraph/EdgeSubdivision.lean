/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeSubdivision
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for subdividing edges of a simple graph

Subdividing the only edge of the complete graph on two vertices gives the path on three vertices,
with the middle vertex new: the end vertices keep degree `1`, the middle vertex has degree `2`, and
the path is a tree because the edge is one. Subdividing the first edge of the path once more gives
the path on four vertices, whose two middle vertices both have degree `2`.
-/

@[expose] public section

open SimpleGraph

namespace MathlibExtTest.Combinatorics.EdgeSubdivision

theorem isSubdivisionStep_top_pathGraph_three :
    IsSubdivisionStep (⊤ : SimpleGraph (Fin 2)) (pathGraph 3) (![0, 2] : Fin 2 → Fin 3) := by
  refine ⟨by decide, 0, 1, 1, by decide, fun x => ?_, by decide, by decide⟩
  rw [Set.mem_range]
  revert x
  decide

theorem isSubdivision_top_pathGraph_three :
    IsSubdivision (⊤ : SimpleGraph (Fin 2)) (pathGraph 3) (![0, 2] : Fin 2 → Fin 3) :=
  .step .refl isSubdivisionStep_top_pathGraph_three

example : ((pathGraph 3).neighborSet 1).encard = 2 :=
  isSubdivision_top_pathGraph_three.encard_neighborSet_of_notMem_range (by decide)

example : ((pathGraph 3).neighborSet 2).encard = 1 := by
  rw [show (2 : Fin 3) = (![0, 2] : Fin 2 → Fin 3) 1 from rfl,
    isSubdivision_top_pathGraph_three.encard_neighborSet_apply, Set.encard_eq_one]
  exact ⟨0, by ext x; fin_cases x <;> simp⟩

example : (pathGraph 3).IsTree :=
  isSubdivision_top_pathGraph_three.isTree_iff.mp (by
    rw [isTree_iff_connected_and_card]
    refine ⟨by decide, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    decide)

theorem isSubdivision_top_pathGraph_four :
    IsSubdivision (⊤ : SimpleGraph (Fin 2)) (pathGraph 4)
      ((![0, 2, 3] : Fin 3 → Fin 4) ∘ ![0, 2]) := by
  refine .step isSubdivision_top_pathGraph_three ⟨by decide, 0, 1, 1, by decide, fun x => ?_,
    by decide, by decide⟩
  rw [Set.mem_range]
  revert x
  decide

example : ((pathGraph 4).neighborSet 2).encard = 2 :=
  isSubdivision_top_pathGraph_four.encard_neighborSet_of_notMem_range (by decide)

example : ∃ (W : Type) (T : SimpleGraph W) (φ : W → Fin 4), IsSubdivision T (pathGraph 4) φ ∧
    T.IsTree ∧ (∀ w, (T.neighborSet w).encard ≠ 2) ∧
    Set.range φ = {x | ((pathGraph 4).neighborSet x).encard ≠ 2} :=
  IsTree.exists_isSubdivision (isSubdivision_top_pathGraph_four.isTree_iff.mp (by
    rw [isTree_iff_connected_and_card]
    refine ⟨by decide, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    decide))

end MathlibExtTest.Combinatorics.EdgeSubdivision
