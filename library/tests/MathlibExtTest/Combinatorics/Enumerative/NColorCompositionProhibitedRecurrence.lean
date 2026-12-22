/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedRecurrence
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

-- Enumerate bounded lists directly, independently of the recurrence.
private def parts (b bound : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (bound + 1)) ×ˢ (Finset.range (bound + 1))).filter
    fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ b ∧ p.2 ≠ b + 1

private def lists (b : ℕ) : ℕ → ℕ → Finset (List (ℕ × ℕ))
  | 0, _ => {[]}
  | fuel + 1, bound => insert [] ((parts b bound).biUnion fun p =>
      (lists b fuel (bound - p.1)).image (List.cons p))

private theorem mem_parts (b bound : ℕ) (p : ℕ × ℕ) :
    p ∈ parts b bound ↔ p.1 ≤ bound ∧ (1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ b ∧ p.2 ≠ b + 1) := by
  simp only [parts, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hp, hv⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨hp, hv⟩
    exact ⟨⟨by omega, by have := hv.2.1; omega⟩, hv⟩

private theorem mem_lists (b bound fuel : ℕ) (l : List (ℕ × ℕ)) :
    l ∈ lists b fuel bound ↔ l.length ≤ fuel ∧ (l.map Prod.fst).sum ≤ bound ∧
      ∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ b ∧ p.2 ≠ b + 1 := by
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
        obtain ⟨hp, hv⟩ := (mem_parts b bound q).mp hq
        obtain ⟨hLength, hsum, hParts⟩ := (ih _ _).mp hw
        exact ⟨hLength, by omega, hv, hParts⟩
      · rintro ⟨hLength, hsum, hp, hParts⟩
        exact ⟨p, (mem_parts b bound p).mpr ⟨by omega, hp⟩,
          l, (ih _ _).mpr ⟨hLength, by omega, hParts⟩, rfl, rfl⟩

private def countingLists (b n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (lists b n n).filter fun l => (l.map Prod.fst).sum = n

private theorem ccoProhibited_eq_countingLists (b n : ℕ) :
    ccoProhibited b n = (countingLists b n).card := by
  have hmem (l : List (ℕ × ℕ)) : l ∈ countingLists b n ↔
      (∀ p ∈ l, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ b ∧ p.2 ≠ b + 1) ∧
      (l.map Prod.fst).sum = n := by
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
  let e : ColorCompProhibited b n ≃ ↥(countingLists b n) :=
    Equiv.subtypeEquivRight fun l => (hmem l).symm
  rw [ccoProhibited, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem ccoProhibitedZ_nat (b n : ℕ) : ccoProhibitedZ b n = ccoProhibited b n := by
  simp [ccoProhibitedZ]

private theorem b1_zero : ccoProhibitedZ 1 0 = 1 := by
  change ccoProhibitedZ 1 ((0 : ℕ) : ℤ) = 1
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b1_one : ccoProhibitedZ 1 1 = 0 := by
  change ccoProhibitedZ 1 ((1 : ℕ) : ℤ) = 0
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b1_two : ccoProhibitedZ 1 2 = 0 := by
  change ccoProhibitedZ 1 ((2 : ℕ) : ℤ) = 0
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b1_three : ccoProhibitedZ 1 3 = 1 := by
  change ccoProhibitedZ 1 ((3 : ℕ) : ℤ) = 1
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b2_one : ccoProhibitedZ 2 1 = 1 := by
  change ccoProhibitedZ 2 ((1 : ℕ) : ℤ) = 1
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b2_two : ccoProhibitedZ 2 2 = 2 := by
  change ccoProhibitedZ 2 ((2 : ℕ) : ℤ) = 2
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b2_three : ccoProhibitedZ 2 3 = 4 := by
  change ccoProhibitedZ 2 ((3 : ℕ) : ℤ) = 4
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b4_one : ccoProhibitedZ 4 1 = 1 := by
  change ccoProhibitedZ 4 ((1 : ℕ) : ℤ) = 1
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b4_two : ccoProhibitedZ 4 2 = 3 := by
  change ccoProhibitedZ 4 ((2 : ℕ) : ℤ) = 3
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem b4_three : ccoProhibitedZ 4 3 = 8 := by
  change ccoProhibitedZ 4 ((3 : ℕ) : ℤ) = 8
  rw [ccoProhibitedZ_nat, ccoProhibited_eq_countingLists]
  decide

private theorem neg (b : ℕ) {m : ℤ} (hm : m < 0) : ccoProhibitedZ b m = 0 := by
  simp [ccoProhibitedZ, not_le.mpr hm]

private noncomputable def recurrenceRhs (b : ℕ) (n : ℤ) : ℤ :=
  3 * ccoProhibitedZ b (n - 1) - ccoProhibitedZ b (n - 2) -
    ccoProhibitedZ b (n - b) + ccoProhibitedZ b (n - b - 2)

-- The first valid size has a zero residual for b = 1, a negative one for b = 2,
-- and two negative residuals when b exceeds n. The enumerated counts also agree.
example : ccoProhibitedZ 1 3 = 1 ∧ recurrenceRhs 1 3 = 1 := by
  exact ⟨b1_three, by norm_num [recurrenceRhs, b1_two, b1_one, b1_zero]⟩

example : ccoProhibitedZ 1 3 = recurrenceRhs 1 3 :=
  ccoProhibitedZ_recurrence 1 (by decide) 3 (by decide)

example : ccoProhibitedZ 2 3 = 4 ∧ recurrenceRhs 2 3 = 4 := by
  refine ⟨b2_three, ?_⟩
  norm_num [recurrenceRhs, b2_two, b2_one, neg]

example : ccoProhibitedZ 4 3 = 8 ∧ recurrenceRhs 4 3 = 8 := by
  refine ⟨b4_three, ?_⟩
  norm_num [recurrenceRhs, b4_two, b4_one, neg]

-- The omitted range cannot include any of the preceding three nonnegative sizes.

example : ccoProhibitedZ 1 0 - recurrenceRhs 1 0 = 1 := by
  norm_num [recurrenceRhs, b1_zero, neg]

example : ccoProhibitedZ 1 1 - recurrenceRhs 1 1 = -2 := by
  norm_num [recurrenceRhs, b1_zero, b1_one, neg]

example : ccoProhibitedZ 1 2 - recurrenceRhs 1 2 = 1 := by
  norm_num [recurrenceRhs, b1_zero, b1_one, b1_two, neg]
