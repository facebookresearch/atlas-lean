/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.SessionTypes.DeconfinedBalancing

/-! # Tests for the balancing of deconfined type configurations -/

namespace Cslib.SessionTypes.Deconfined.BalancingTests

variable {P L : Type}

-- The balancing relation is the greatest fixed point of one unfolding of the rules.
example (c : Bool) (G : GlobalType P L) (M : List (Message P L)) :
    BalancingStep c (balancing c).1 G M ↔ (balancing c).1 G M := by
  refine ⟨fun h => (balancing c).2.2 (BalancingStep c (balancing c).1) ?_ G M h,
    (balancing c).2.1 G M⟩
  exact fun G' M' h' => h'.mono (balancing c).2.1

-- The two conditions of the specification determine the relation.
example (c : Bool) (B : GlobalType P L → List (Message P L) → Prop)
    (hB : (∀ G M, B G M → BalancingStep c B G M) ∧
      ∀ R : GlobalType P L → List (Message P L) → Prop,
        (∀ G M, R G M → BalancingStep c R G M) → ∀ G M, R G M → B G M) :
    B = (balancing c).1 := by
  funext G M
  exact propext ⟨(balancing c).2.2 B hB.1 G M, hB.2 _ (balancing c).2.1 G M⟩

-- Dropping the readability side conditions: a balanced configuration is weakly balanced.
example (G : GlobalType P L) (M : List (Message P L)) (h : (balancing true).1 G M) :
    (balancing false).1 G M := by
  refine (balancing false).2.2 (balancing true).1 (fun G' M' h' => ?_) G M h
  have hs := (balancing true).2.1 G' M' h'
  revert hs
  unfold BalancingStep
  generalize G'.dest = d
  rcases d with ⟨_ | c | c, k⟩
  · exact id
  · exact fun hs i => ⟨(hs i).1, by simp⟩
  · rintro ⟨j, M'', hM, hR, -⟩
    exact ⟨j, M'', hM, hR, by simp⟩

-- A terminated protocol with an empty queue is balanced, in both senses.
example (c : Bool) (G : GlobalType P L) (hG : G.dest.1 = .done) : (balancing c).1 G [] := by
  refine (balancing c).2.2 (fun G' M' => G'.dest.1 = .done ∧ M' = []) (fun G' M' h => ?_) G []
    ⟨hG, rfl⟩
  obtain ⟨hd, rfl⟩ := h
  revert hd
  unfold BalancingStep
  generalize G'.dest = d
  rcases d with ⟨_ | c | c, k⟩ <;> simp

-- A terminated protocol with a pending message is not balanced, in either sense.
example (c : Bool) (G : GlobalType P L) (hG : G.dest.1 = .done) (m : Message P L)
    (M : List (Message P L)) : ¬ (balancing c).1 G (m :: M) := by
  intro h
  have hs := (balancing c).2.1 G (m :: M) h
  revert hs hG
  unfold BalancingStep
  generalize G.dest = d
  rcases d with ⟨_ | c | c, k⟩ <;> simp

/-! ### A terminated protocol -/

-- The term `End`: the `done` head with no continuation.
private def endPre : PreGlobalType Unit Unit := PFunctor.M.mk ⟨Head.done, PEmpty.elim⟩

private theorem endPre_head : endPre.head = Head.done := PFunctor.M.head_mk _

-- `End` is its only subterm, so it is regular.
private theorem endPre_regular : endPre.Regular := by
  refine (Set.finite_singleton endPre).subset fun G' h => ?_
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, -⟩ := hstep
    rw [Set.mem_singleton_iff] at ih
    subst ih
    exact PEmpty.elim (cast (congrArg Head.Branch endPre_head) i)

-- The terminated protocol `End` with an empty queue is balanced.
example : (balancing true).1 (⟨endPre, endPre_regular⟩ : GlobalType Unit Unit) [] := by
  refine (balancing true).2.2 (fun G' M' => G'.dest.1 = .done ∧ M' = []) (fun G' M' h => ?_) _ []
    ⟨endPre_head, rfl⟩
  obtain ⟨hd, rfl⟩ := h
  revert hd
  unfold BalancingStep
  generalize G'.dest = d
  rcases d with ⟨_ | c | c, k⟩ <;> simp

end Cslib.SessionTypes.Deconfined.BalancingTests
