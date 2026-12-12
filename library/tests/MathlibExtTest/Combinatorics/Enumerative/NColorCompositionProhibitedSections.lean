/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedSections
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

-- Independently enumerate bounded lists, adapting the enumerator in the recurrence tests.
private def parts (P : ℕ × ℕ → Prop) [DecidablePred P] (bound : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (bound + 1)) ×ˢ (Finset.range (bound + 1))).filter
    fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ P p

private def lists (P : ℕ × ℕ → Prop) [DecidablePred P] : ℕ → ℕ → Finset (List (ℕ × ℕ))
  | 0, _ => {[]}
  | fuel + 1, bound => insert [] ((parts P bound).biUnion fun p =>
      (lists P fuel (bound - p.1)).image (List.cons p))

private theorem mem_parts (P : ℕ × ℕ → Prop) [DecidablePred P] (bound : ℕ) (p : ℕ × ℕ) :
    p ∈ parts P bound ↔ p.1 ≤ bound ∧ (1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ P p) := by
  simp only [parts, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨hp, hv⟩
    exact ⟨⟨by omega, by have := hv.2.1; omega⟩, hv⟩

private theorem mem_lists (P : ℕ × ℕ → Prop) [DecidablePred P]
    (bound fuel : ℕ) (l : List (ℕ × ℕ)) :
    l ∈ lists P fuel bound ↔ l.length ≤ fuel ∧ (l.map Prod.fst).sum ≤ bound ∧
      ∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ P p := by
  induction fuel generalizing bound l with
  | zero => cases l <;> simp [lists]
  | succ fuel ih =>
    cases l with
    | nil => simp [lists]
    | cons p l =>
      simp only [lists, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
        Finset.mem_image, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff,
        List.forall_mem_cons, List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨q, hq, w, hw, rfl, rfl⟩
        obtain ⟨hp, hv⟩ := (mem_parts P bound q).mp hq
        obtain ⟨hLength, hsum, hParts⟩ := (ih _ _).mp hw
        exact ⟨hLength, by omega, hv, hParts⟩
      · rintro ⟨hLength, hsum, hp, hParts⟩
        exact ⟨p, (mem_parts P bound p).mpr ⟨by omega, hp⟩,
          l, (ih _ _).mpr ⟨hLength, by omega, hParts⟩, rfl, rfl⟩

private def countingLists (P : ℕ × ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Finset (List (ℕ × ℕ)) :=
  (lists P n n).filter fun l => (l.map Prod.fst).sum = n

private theorem card_eq_countingLists (P : ℕ × ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Nat.card {l : List (ℕ × ℕ) // (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ P p) ∧
      (l.map Prod.fst).sum = n} = (countingLists P n).card := by
  have hmem (l : List (ℕ × ℕ)) : l ∈ countingLists P n ↔
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ P p) ∧ (l.map Prod.fst).sum = n := by
    simp only [countingLists, Finset.mem_filter, mem_lists]
    constructor
    · rintro ⟨⟨_, _, hl⟩, hs⟩
      exact ⟨hl, hs⟩
    · rintro ⟨hl, hs⟩
      refine ⟨⟨?_, hs.le, hl⟩, hs⟩
      rw [← List.length_map (f := Prod.fst), ← hs]
      apply List.length_le_sum_of_one_le
      intro k hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
      exact (hl p hp).1.trans (hl p hp).2.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun l => (hmem l).symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem countA (n : ℕ) :
    ccoProhibited 1 n = (countingLists (fun p => p.2 ≠ 1 ∧ p.2 ≠ 2) n).card :=
  card_eq_countingLists (fun p => p.2 ≠ 1 ∧ p.2 ≠ 2) n

private theorem countB (n : ℕ) :
    ccoProhibit2 n = (countingLists (fun p => p.2 ≠ 2) n).card :=
  card_eq_countingLists (fun p => p.2 ≠ 2) n

example : ccoProhibited 1 0 = 1 ∧ ccoProhibited 1 1 = 0 ∧ ccoProhibited 1 2 = 0 := by
  rw [countA, countA, countA]
  decide

example : ccoProhibit2 0 = 1 ∧ ccoProhibit2 1 = 1 ∧ ccoProhibit2 2 = 2 := by
  rw [countB, countB, countB]
  decide

set_option maxRecDepth 8192 in
example : ccoProhibited 1 3 = 1 ∧ ccoProhibited 1 6 = 5 ∧ ccoProhibited 1 9 = 28 := by
  rw [countA, countA, countA]
  decide

example : ccoProhibit2 1 = 1 ∧ ccoProhibit2 3 = 5 ∧ ccoProhibit2 5 = 28 := by
  rw [countB, countB, countB]
  decide

-- The first index after the three initial values uses the subsequence identity.
example : ccoProhibited 1 12 = ccoProhibit2 7 :=
  ccoProhibited_one_three_mul 4 (by decide)
