/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MeteredParkingShuffleCount

namespace MetaMathlibExt

open Finset

-- Test all sixteen tails by computing the first preferences that fit each threshold.
private theorem filter_small_shuffle (k : ℕ) (hk : k ∈ Icc 1 4) :
    (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 k π) =
      univ.filter (fun π =>
        (univ.filter fun j : Fin 4 => ∀ t : Fin 4,
          (if t ≤ j then 1 else 0) + (univ.filter fun i => t ≤ π i).card ≤ 4 - t.val) =
            univ.filter fun j : Fin 4 => j.val < k) := by
  ext π
  simp only [mem_filter, mem_univ, true_and,
    ← firstEntrySet_eq_iff_isParkingShuffle (m' := 2) (by decide) hk,
    isPartialParkingFunction_cons_iff]

example : (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 1 π) = ∅ := by
  rw [filter_small_shuffle 1 (by decide)]
  decide

example : (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 2 π) =
    {![2, 2], ![2, 3], ![3, 2]} := by
  rw [filter_small_shuffle 2 (by decide)]
  decide

example : (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 3 π) =
    {![0, 3], ![1, 3], ![3, 0], ![3, 1]} := by
  rw [filter_small_shuffle 3 (by decide)]
  decide

-- The three formulas give the independently enumerated sizes, in the same order.
example :
    (if 4 - (2 + 1) + 1 < 1 then (2 : ℕ).choose (4 - 1) * (4 - (2 + 1) + 1) *
      1 ^ (2 + 1 + 1 - 4 - 2) * (4 - 1 + 1) ^ (4 - 1 - 1)
      else if 1 = 4 - (2 + 1) + 1 then (2 + 1) ^ (2 + 1 - 2) else 0) = 0 ∧
    (if 4 - (2 + 1) + 1 < 2 then (2 : ℕ).choose (4 - 2) * (4 - (2 + 1) + 1) *
      2 ^ (2 + 1 + 2 - 4 - 2) * (4 - 2 + 1) ^ (4 - 2 - 1)
      else if 2 = 4 - (2 + 1) + 1 then (2 + 1) ^ (2 + 1 - 2) else 0) = 3 ∧
    (if 4 - (2 + 1) + 1 < 3 then (2 : ℕ).choose (4 - 3) * (4 - (2 + 1) + 1) *
      3 ^ (2 + 1 + 3 - 4 - 2) * (4 - 3 + 1) ^ (4 - 3 - 1)
      else if 3 = 4 - (2 + 1) + 1 then (2 + 1) ^ (2 + 1 - 2) else 0) = 4 := by decide

-- At k = 4 no letter is high; the eight low words exclude the pair (2, 2).
example : (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 4 π) =
    {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2], ![2, 0], ![2, 1]} := by
  rw [filter_small_shuffle 4 (by decide)]
  decide

-- Apply the public count at the upper endpoint, where the high word is empty.
example : (univ.filter fun π : Fin 2 → Fin 4 => IsParkingShuffle 2 4 4 π).card = 8 :=
  isParkingShuffle_card (by decide) (by decide)

-- Compute independently by checking thresholds on all words, with the head counted separately.
private theorem fixed_head_card_thresholds (r n j : ℕ) :
    (univ.filter fun f : Fin (r + 1) → Fin n =>
      IsPartialParkingFunction (r + 1) n f ∧ (f 0).val + 1 = j).card =
    (univ.filter fun f : Fin (r + 1) → Fin n =>
      (∀ t : Fin n, (if t ≤ f 0 then 1 else 0) +
        (univ.filter fun i => t ≤ Fin.tail f i).card ≤ n - t.val) ∧ (f 0).val + 1 = j).card := by
  congr 1
  ext f
  have h := isPartialParkingFunction_cons_iff (f 0) (Fin.tail f)
  rw [Fin.cons_self_tail] at h
  simp only [mem_filter_univ, h]

-- With three cars and four spots only the tail (4, 4) fails when the first entry is 2.
example : (univ.filter fun f : Fin 3 → Fin 4 =>
    IsPartialParkingFunction 3 4 f ∧ (f 0).val + 1 = 2).card = 15 := by
  rw [fixed_head_card_thresholds 2]
  decide

-- Example 9 of the source: four of the sixteen tails fail when the first entry is 3.
example : (univ.filter fun f : Fin 3 → Fin 4 =>
    IsPartialParkingFunction 3 4 f ∧ (f 0).val + 1 = 3).card = 12 := by
  rw [fixed_head_card_thresholds 2]
  decide

-- With one car, even the last preference always parks.
example : (univ.filter fun f : Fin 1 → Fin 4 =>
    IsPartialParkingFunction 1 4 f ∧ (f 0).val + 1 = 4).card = 1 := by
  rw [fixed_head_card_thresholds 0]
  decide

-- The closed forms on either side of the threshold agree with the independent counts.
example : (univ.filter fun f : Fin 3 → Fin 4 =>
    IsPartialParkingFunction 3 4 f ∧ (f 0).val + 1 = 2).card = 15 := by
  have h := parkingFunction_first_entry_card (m := 3) (n := 4) (j := 2)
    (by decide) (by decide) (by decide)
  exact h.trans (by decide)

example : (univ.filter fun f : Fin 3 → Fin 4 =>
    IsPartialParkingFunction 3 4 f ∧ (f 0).val + 1 = 3).card = 12 := by
  have h := parkingFunction_first_entry_card (m := 3) (n := 4) (j := 3)
    (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- With constant parts the two positions in s hold 3 + 1 and the remaining position holds 1.
example : parkingShuffleJoin (m' := 3) (n := 5) (k := 3) (by decide)
    (⟨{0, 2}, by decide⟩ : {s : Finset (Fin 3) // s.card = 5 - 3})
    (fun _ => 1 : Fin 1 → Fin 2) (fun _ => 1 : Fin 2 → Fin 2) = ![4, 1, 4] := by
  decide

-- The inverse of the decomposition assembles a parking shuffle from a valid triple of parts.
example :
    ((parkingShuffleEquiv (m' := 3) (n := 5) (k := 3) (by decide) (by decide)).symm
      ⟨⟨{0, 2}, by decide⟩, ⟨(fun _ => 1 : Fin 1 → Fin 2), by decide⟩,
        ⟨(fun _ => 0 : Fin 2 → Fin 2), by decide⟩⟩ : Fin 3 → Fin 5) = ![3, 1, 3] := by
  rw [parkingShuffleEquiv_symm_apply_coe]
  decide

end MetaMathlibExt
