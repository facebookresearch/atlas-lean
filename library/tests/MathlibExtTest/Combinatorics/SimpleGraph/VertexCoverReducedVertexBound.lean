/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.VertexCoverReducedVertexBound
import Mathlib.Combinatorics.SimpleGraph.VertexCover

namespace SimpleGraph.VertexCoverReducedVertexBound

-- The empty graph is allowed at budget zero.
example : Fintype.card (Fin 0) ≤ 2 * 0 ^ 2 :=
  card_verts_le_two_mul_sq_of_reduced (⊥ : SimpleGraph (Fin 0)) 0
    (by decide) (by decide) (by decide)

-- At budget one, both ends of a single edge have the maximum allowed degree.
example : Fintype.card (Fin 2) ≤ 2 * 1 ^ 2 :=
  card_verts_le_two_mul_sq_of_reduced (⊤ : SimpleGraph (Fin 2)) 1
    (by decide) (by decide) card_edgeFinset_le_card_choose_two

private abbrev pairs : SimpleGraph (Fin 4 × Bool) :=
  fromRel fun v w => v.1 = w.1

-- Four disjoint edges attain the bound at budget two.
example : Fintype.card (Fin 4 × Bool) ≤ 2 * 2 ^ 2 := by
  have hdeg : ∀ v, pairs.degree v = 1 := by decide
  apply pairs.card_verts_le_two_mul_sq_of_reduced 2 (by simp [hdeg]) (by simp [hdeg])
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← pairs.sum_degrees_eq_twice_card_edges]
  simp [hdeg]

-- Every cover of this graph needs at least four vertices, one from each pair.
example (C : Finset (Fin 4 × Bool)) (hC : pairs.IsVertexCover ↑C) : 4 ≤ C.card := by
  have h : Finset.univ ⊆ C.image Prod.fst := by
    intro i _
    have e : pairs.Adj (i, false) (i, true) := by simp [pairs]
    rcases hC e with hi | hi
    · exact Finset.mem_image.mpr ⟨(i, false), hi, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i, true), hi, rfl⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

end SimpleGraph.VertexCoverReducedVertexBound
