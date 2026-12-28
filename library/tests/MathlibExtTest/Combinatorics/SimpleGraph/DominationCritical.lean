/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.DominationCritical
import Mathlib.Combinatorics.SimpleGraph.Star

/-! # Tests for critical, redundant and intermittent vertices -/

namespace SimpleGraph

-- Two leaves suffice, and the second rule then applies at either leaf.
example : (starGraph (0 : Fin 3)).IsDominationCritical 0 ∧
    (starGraph (0 : Fin 3)).IsDominationRedundant 1 := by
  have hc : (starGraph (0 : Fin 3)).IsDominationCritical 0 :=
    isDominationCritical_of_two_leaves (a := 1) (b := 2) (by decide)
      (starGraph_center_adj (by decide)) (starGraph_center_adj (by decide))
      (degree_starGraph_of_ne_center (by decide)) (degree_starGraph_of_ne_center (by decide))
  refine ⟨hc, isDominationRedundant_of_forall_adj_critical
    ⟨0, starGraph_center_adj' (by decide)⟩ ?_⟩
  intro w hw
  have hw0 : w = 0 := (starGraph_adj.mp hw).2.resolve_left (by decide)
  exact hw0 ▸ hc

-- Nonemptiness in the second rule matters: an isolated vertex is forced in.
example : (⊥ : SimpleGraph Unit).IsDominationCritical () := by
  intro M hM
  simpa using hM.1 ()

-- One leaf does not force a vertex: either endpoint alone dominates a single edge.
example : (⊤ : SimpleGraph Bool).IsDominationIntermittent true := by
  let G : SimpleGraph Bool := ⊤
  have dom (b : Bool) : G.IsDominating ↑({b} : Finset Bool) := by
    intro x
    by_cases hx : x = b
    · exact Or.inl (by simp [hx])
    · exact Or.inr ⟨b, by simp, Ne.symm hx⟩
  have one : G.dominationNumber = 1 := by
    obtain ⟨M, hcard, hd⟩ := G.exists_dominationNumber_eq_card
    have hne : M.Nonempty := by
      rcases hd true with ht | ⟨x, hx, -⟩
      · exact ⟨true, ht⟩
      · exact ⟨x, hx⟩
    exact le_antisymm (by simpa using G.dominationNumber_le_card (dom true))
      (hcard ▸ Finset.card_pos.mpr hne)
  have hM : G.IsMinimumDominating {true} := ⟨dom true, by simp [one]⟩
  apply (hM.isDominationIntermittent_iff (I := ∅) (O := ∅) (by simp) (by simp) true).mpr
  exact ⟨{false}, dom false, by simp⟩

end SimpleGraph
