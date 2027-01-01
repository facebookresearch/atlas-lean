/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexCoverDeleteHighDegree
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph

-- Deleting the center leaves no edges. The empty cover then fits the reduced budget.
example : ∃ C : Finset (Fin 4), (starGraph (0 : Fin 4)).IsVertexCover ↑C ∧ C.card ≤ 1 := by
  apply (vertexCover_iff_delete_of_lt_degree (starGraph (0 : Fin 4)) (v := 0)
    (le_refl 1) (by decide)).mpr
  exact ⟨∅, by unfold IsVertexCover; decide, by decide⟩

-- Deleting a vertex of a triangle leaves an edge, which cannot be covered at budget zero.
example : ¬ ∃ C : Finset (Fin 3), (⊤ : SimpleGraph (Fin 3)).IsVertexCover ↑C ∧
    C.card ≤ 1 := by
  rw [vertexCover_iff_delete_of_lt_degree _ (v := 0) (le_refl 1) (by decide)]
  rintro ⟨D, hD, hcard⟩
  have hempty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  subst D
  revert hD
  unfold IsVertexCover
  decide

-- Two stars on the same vertices have a cover consisting of their two centers.
-- Deleting one center leaves edges at the other and reduces the budget to one.
example :
    ∃ D : Finset {x : Fin 4 // x ≠ 0},
      ((starGraph (0 : Fin 4) ⊔ starGraph 1).induce {x | x ≠ 0}).IsVertexCover ↑D ∧
      D.card ≤ 1 := by
  apply (vertexCover_iff_delete_of_lt_degree (starGraph (0 : Fin 4) ⊔ starGraph 1)
    (v := 0) (b := 2) (by decide) (by decide)).mp
  exact ⟨{0, 1}, by unfold IsVertexCover; decide, by decide⟩
