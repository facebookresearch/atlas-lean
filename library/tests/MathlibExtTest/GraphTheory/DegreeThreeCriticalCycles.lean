/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

-- Unfold the two public predicates here to test their precise boundary cases and quantifiers.
import all MathlibExt.GraphTheory.DegreeThreeCriticalCycles

/-! # Boundary cases for degree three criticality -/

open SimpleGraph Finset MathlibExt.GraphTheory.DegreeThreeCriticalCyclesErdosProblem815Wanted

-- The required edge count uses truncated subtraction.
example : IsDegreeThreeCritical (⊥ : SimpleGraph (Fin 0)) := by
  refine ⟨by simp, ?_⟩
  rintro s ⟨i, _⟩
  exact Fin.elim0 i

-- The full set in K₄ has minimum degree three; only proper subsets are tested.
example : IsDegreeThreeCritical (⊤ : SimpleGraph (Fin 4)) := by
  constructor
  · rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
    decide
  · intro s hs hne
    obtain ⟨x, hx⟩ := hs
    refine ⟨x, hx, ?_⟩
    have hlt := card_lt_card (ssubset_univ_iff.mpr hne)
    calc
      _ = #(s.erase x) := congrArg Finset.card (by ext; simp [ne_comm, and_comm])
      _ ≤ 2 := by
        rw [card_erase_of_mem hx]
        simp at hlt
        omega

-- The forbidden length is fixed before the lower bound on the graph order.
example : ∃ k : ℕ, 3 ≤ k ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
    IsDegreeThreeCritical G ∧ ∀ v (p : G.Walk v v), p.IsCycle → p.length ≠ k := by
  simpa [degreeThreeCriticalContainsCycles, Filter.eventually_atTop, not_forall, not_and,
    not_imp] using degreeThreeCriticalContainsCycles_refuted
