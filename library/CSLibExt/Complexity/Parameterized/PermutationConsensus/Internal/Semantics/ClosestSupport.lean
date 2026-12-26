/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestDummy

/-! # Closest Support -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma moveCount_eq_cycleType (p : Perm α) :
    moveCount p = p.cycleType.sum - p.cycleType.card := by
  have h := p.sum_cycleType_le
  unfold moveCount
  rw [cycleQuotientCount_eq, card_fixedPoints]
  omega

-- Every nontrivial cycle of size a contributes a-1 to the count and a
-- moved symbols. This gives the branching bound uniformly on finite alphabets.
lemma support_card_le_twice_moveCount (p : Perm α) : p.supportFinset.card ≤ 2 * moveCount p := by
  have hsum (l : Multiset ℕ) (h : ∀ j ∈ l, 2 ≤ j) : 2 * l.card ≤ l.sum := by
    induction l using Multiset.induction_on with
    | empty => rfl
    | cons a l ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      have ht := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  have h := hsum p.cycleType (fun j hj => two_le_of_mem_cycleType hj)
  rw [moveCount_eq_cycleType, ← sum_cycleType]
  omega

end Cslib.Complexity.PermutationConsensus.ClosestSearch
