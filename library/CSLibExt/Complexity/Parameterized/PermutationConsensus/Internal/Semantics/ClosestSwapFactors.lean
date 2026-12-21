/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestDummy

/-! # Closest Swap Factors -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma exists_moved {p : Perm α} (h : p ≠ 1) : ∃ a, p a ≠ a := by
  classical
  by_contra hnone
  apply h
  ext a
  by_contra ha
  exact hnone ⟨a,ha⟩

-- Reuse the exact change of the number of cycles, including fixed points,
-- rather than using a Hamming-distance approximation to swap distance.
lemma factors_at_moveCount (p : Perm α) :
    ∃ moves : List (Perm α), moves.prod = p ∧ moves.length = moveCount p ∧
      ∀ q ∈ moves, q.IsSwap := by
  classical
  suffices h : ∀ (n : ℕ) (p : Perm α), moveCount p = n →
      ∃ moves : List (Perm α), moves.prod = p ∧ moves.length = n ∧ ∀ q ∈ moves, q.IsSwap from
    h (moveCount p) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp
    by_cases he : p = 1
    · subst p
      have hz : n = 0 := by simpa only [moveCount, cycleQuotientCount_one, Nat.sub_self] using
        hp.symm
      exact ⟨[],rfl,hz.symm,fun _ h => (List.not_mem_nil h).elim⟩
    · obtain ⟨a,ha⟩ := exists_moved he
      let τ := swap a (p a)
      let q := τ * p
      have hsame : p.SameCycle a (p a) := ⟨1, by simp only [zpow_one]⟩
      have hc : cycleQuotientCount q = cycleQuotientCount p + 1 :=
        cycleQuotientCount_swap_mul_of_sameCycle ha.symm hsame
      have hq := cycleQuotientCount_le_card q
      have hs : moveCount q + 1 = n := by
        simp only [moveCount] at hp ⊢
        omega
      obtain ⟨ms,hm,hn,hall⟩ := ih (moveCount q) (by omega) q rfl
      refine ⟨τ :: ms, ?_, ?_, ?_⟩
      · rw [List.prod_cons,hm]
        change τ*(τ*p)=p
        rw [← mul_assoc, show τ*τ=1 from swap_mul_self _ _, one_mul]
      · simp only [List.length_cons,hn,hs]
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst x; exact ⟨a,p a,ha.symm,rfl⟩
        · exact hall x hx

lemma moveCount_le_iff_swap_factors (p : Perm α) (d : ℕ) :
    moveCount p ≤ d ↔ ∃ moves : List (Perm α), moves.prod = p ∧ moves.length ≤ d ∧
      ∀ q ∈ moves, q.IsSwap := by
  constructor
  · intro h
    obtain ⟨moves,hm,hn,hS⟩ := factors_at_moveCount p
    exact ⟨moves,hm,hn.le.trans h,hS⟩
  · rintro ⟨moves,rfl,hlen,hs⟩
    exact (card_sub_cycleQuotientCount_le_length hs).trans hlen

end Cslib.Complexity.PermutationConsensus.ClosestSearch
