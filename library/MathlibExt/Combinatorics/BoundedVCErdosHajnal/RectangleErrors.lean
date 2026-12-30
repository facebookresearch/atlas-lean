/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.EqualChunks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Error counts between blocks

Rectangular counts of adjacency errors can be summed over disjoint blocks. A greedy selection
avoids pairs with large counts without requiring a symmetric row approximation.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

/-- Number of entries of the Boolean relation `R` differing from `c` in `A × B`. -/
@[expose] public def errors {V : Type*} (R : V → V → Bool) (c : Bool) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => R x y ≠ c).card

/-- For a symmetric relation, transposing the rectangle does not change its error count. -/
public theorem errors_comm {V : Type*} {R : V → V → Bool} (hs : ∀ x y, R x y = R y x)
    (c : Bool) (A B : Finset V) : errors R c A B = errors R c B A := by
  simp only [errors, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [hs x y]

/-- Counting a fixed set over disjoint blocks counts no element twice. -/
public theorem sum_inter_card_le {V : Type*} [DecidableEq V] (C : Finset (Finset V))
    (hd : (C : Set (Finset V)).PairwiseDisjoint id) (E : Finset V) :
    ∑ B ∈ C, (B ∩ E).card ≤ E.card := by
  have hdis : (C : Set (Finset V)).PairwiseDisjoint (fun B => B ∩ E) :=
    fun _ ha _ hb ne => (hd ha hb ne).mono inter_subset_left inter_subset_left
  rw [← card_biUnion hdis]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

/-- If each element of a finite set `S` forbids at most `b` other elements of `S`, then
`k(b+1) ≤ |S|` allows a choice of `k` elements such that no two forbid one another in both
directions. -/
public theorem select_pairs {I : Type*} [DecidableEq I] (S : Finset I) (bad : I → Finset I)
    (k b : ℕ) (hs : k * (b + 1) ≤ S.card) (hb : ∀ i ∈ S, (bad i ∩ S).card ≤ b) :
    ∃ J ⊆ S, J.card = k ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → j ∉ bad i ∨ i ∉ bad j := by
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    let banned := insert i (bad i ∩ S)
    have hu : banned ⊆ S := insert_subset hi inter_subset_right
    have hnum : banned.card ≤ b + 1 := (card_insert_le ..).trans (Nat.succ_le_succ (hb i hi))
    obtain ⟨J, hJ, hcard, hpair⟩ := ih (S \ banned) (by rw [card_sdiff_of_subset hu]; omega)
      (fun j hj => (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)).trans
        (hb j (mem_sdiff.mp hj).1))
    have ni : i ∉ J := fun e => (mem_sdiff.mp (hJ e)).2 (mem_insert_self ..)
    have hn (j) (hj : j ∈ J) : j ∉ bad i := fun e => (mem_sdiff.mp (hJ hj)).2
      (mem_insert_of_mem (mem_inter.mpr ⟨e, (mem_sdiff.mp (hJ hj)).1⟩))
    refine ⟨insert i J, insert_subset hi (hJ.trans sdiff_subset), by simp [ni, hcard], ?_⟩
    intro a ha c hc ne
    by_cases ea : a = i
    · subst a
      exact Or.inl (hn c (mem_of_mem_insert_of_ne hc ne.symm))
    by_cases ec : c = i
    · subst c
      exact Or.inr (hn a (mem_of_mem_insert_of_ne ha ea))
    exact hpair _ (mem_of_mem_insert_of_ne ha ea) _ (mem_of_mem_insert_of_ne hc ec) ne

end MathlibExt.Combinatorics.PureBlocks
