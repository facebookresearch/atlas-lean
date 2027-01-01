/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Deleting one name can hide a change in random serial assignment -/

@[expose] public section
namespace MathlibExt.GameTheory.HiddenPriorityAllocation
open Finset

/-- **Priority list from privately swapped neighboring pairs.** There are $n$ pairs
of agents. Pair $j$ has names $2j,2j+1$; pairs are processed in index order. Inside
the pair, reverse their order if $j$ belongs to the swap set. The same two names occur
in either case. Swap sets are finite and the lottery only uses indices below $n$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The priority devices and the acceptable-object lists are defined here. -/
def queue (S : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => queue S n ++ (if n ∈ S then [2 * n + 1, 2 * n] else [2 * n, 2 * n + 1])

/-- **Every one-name deletion can conceal whether a terminal good is ever allocated.**
Assume at least one pair. Choose the swap set uniformly among the even-cardinality subsets,
or uniformly among the odd ones. Erasing any named agent from the *record* gives identically
distributed
priority lists: for that name an involution of the possible swap sets exchanges parity
and preserves the entire observed list. Allocation itself still serves all names. Agent
$i$ requests object $i$, then $i+1$ if the first is occupied, otherwise takes nothing
if both are occupied. Object zero is reserved from the start. The last object is taken
exactly for the empty swap set, which has positive mass only under the even lottery.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns feasible
payoff comparisons. The indistinguishable priority orders and allocation switch are proved here. -/
theorem hidden (n : ℕ) (live : 0 < n) :
    let take := fun (A : Finset ℕ) (i : ℕ) => if i ∈ A then insert (i + 1) A else insert i A
    let seen := fun m (L : List ℕ) => L.filter (fun i => decide (i ≠ m))
    let legal := fun S : Finset ℕ => S ⊆ range n
    (∀ S, legal S → (2 * n ∈ (queue S n).foldl take {0} ↔ S=∅)) ∧
      (∃ S, legal S ∧ S.card % 2=1) ∧ ∀ m<2 * n,∃ f : Finset ℕ → Finset ℕ,
        Function.Involutive f ∧ ∀ S, legal S → legal (f S) ∧
          (f S).card % 2=1 - S.card % 2 ∧ seen m (queue (f S) n)=seen m (queue S n) := by
  intro take seen legal
  have reach (S : Finset ℕ) k :
      let A := (queue S k).foldl take {0}
      (∀ i ∈ A, i≤2 * k) ∧ (2 * k ∈ A ↔ ∀ j<k, j ∉ S) := by
    induction k with
    | zero => simp [queue]
    | succ k ih =>
      let A := (queue S k).foldl take {0}; have bound : ∀ i ∈ A, i≤2 * k := ih.1
      have edge : 2 * k ∈ A ↔ ∀ j<k, j ∉ S := ih.2
      have fresh : 2 * k + 1 ∉ A := fun h => by have b := bound _ h; omega
      have last : 2 * (k + 1) ∉ A := fun h => by have b := bound _ h; omega
      have id : 2 * (k + 1)=2 * k + 1 + 1 := by omega
      have grow : (∀ j<k + 1, j ∉ S) ↔ (∀ j<k, j ∉ S) ∧ k ∉ S := by
        constructor
        · intro h; exact ⟨fun j l => h j (by omega), h k (by omega)⟩
        · rintro ⟨h, g⟩ j l; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|a
          · exact h j a
          · simpa only [a] using g
      rw [id] at last; dsimp only; rw [queue, List.foldl_append]; change _ ∧ _
      generalize hA : (queue S k).foldl take {0} = A'
      change A=A' at hA; subst A'
      rw [grow,← edge]
      by_cases flip : k ∈ S <;> by_cases hit : 2 * k ∈ A
      · simp only [flip, ↓reduceIte, List.foldl_cons, List.foldl, fresh, mem_insert,
          Nat.left_eq_add, one_ne_zero, hit, or_true,
          or_false, insert_eq_of_mem, id, forall_eq_or_imp,
          le_add_iff_nonneg_right, zero_le, true_and, Nat.add_eq_left, last,
          or_self, not_true_eq_false, and_false, and_true, take]
        first | omega | grind only
      · simp only [flip, ↓reduceIte, List.foldl_cons, List.foldl, fresh, mem_insert,
          Nat.left_eq_add, one_ne_zero, hit, or_self, id, forall_eq_or_imp,
          le_add_iff_nonneg_right, zero_le, true_and, Nat.add_eq_left, last,
          or_false, not_true_eq_false, and_self, iff_false, take]
        first | omega | grind only
      · simp only [flip, ↓reduceIte, List.foldl_cons, List.foldl, hit, mem_insert,
          fresh, or_false, id, forall_eq_or_imp,
          Std.le_refl, le_add_iff_nonneg_right, zero_le, true_and,
          Nat.add_eq_left, one_ne_zero, last, or_self, not_false_eq_true,
          and_self, and_true, take]
        first | omega | grind only
      · simp only [flip, ↓reduceIte, List.foldl_cons, List.foldl, hit, mem_insert,
          Nat.add_eq_left, one_ne_zero, fresh, or_self, id, forall_eq_or_imp,
          le_add_iff_nonneg_right, zero_le, true_and, last, or_false, false_or,
          not_false_eq_true, and_true, iff_false, take]
        first | omega | grind only
  refine ⟨?_,⟨{0}, ?_, by simp⟩, ?_⟩
  · intro S allowed; rw [(reach S n).2]; constructor
    · intro no; apply eq_empty_iff_forall_notMem.mpr; intro j h
      exact no j (mem_range.mp (allowed h)) h
    · rintro rfl; simp
  · exact singleton_subset_iff.mpr (mem_range.mpr live)
  · intro m hm; let j := m / 2; have jn : j<n := by dsimp [j]; omega
    have mj : m=2 * j ∨ m=2 * j + 1 := by dsimp [j]; omega
    let f := fun S : Finset ℕ => if j ∈ S then S.erase j else insert j S
    have other S k (ne : k≠j) : k ∈ f S ↔ k ∈ S := by dsimp [f]; split_ifs <;> simp [ne]
    have inv : Function.Involutive f := by
      intro S; by_cases v : j ∈ S <;> simp [f, v]
    have same S k : seen m (queue (f S) k)=seen m (queue S k) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only [seen] at ih ⊢; simp only [queue, List.filter_append, ih]; congr 1
        by_cases eq : k=j
        · subst k; rcases mj with a|a <;> rw [a] <;> split_ifs <;> simp
        · by_cases hit : k ∈ S
          · simp [hit, (other S k eq).2 hit]
          · have absent : k ∉ f S := fun h => hit ((other S k eq).1 h)
            simp [hit, absent]
    refine ⟨f, inv, ?_⟩; intro S hs; refine ⟨?_, ?_, same S n⟩
    · intro k hk; by_cases eq : k=j
      · rw [eq]; exact mem_range.mpr jn
      · exact hs ((other S k eq).1 hk)
    · dsimp [f]; split_ifs with z
      · rw [card_erase_of_mem z]; have pos := card_pos.mpr ⟨_, z⟩; omega
      · rw [card_insert_of_notMem z]; omega

end MathlibExt.GameTheory.HiddenPriorityAllocation
