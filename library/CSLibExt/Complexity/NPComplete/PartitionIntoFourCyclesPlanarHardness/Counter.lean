/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The eight-out-of-twenty array

The selected inputs turn east on successive rows from the bottom up, starting at row 7.
The prefix count determines both the turn and every segment of the path.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Array

open Finset

/-- A unit goes east or down, or stays to fill the site's own demand. Each row must send
one unit out of the right edge. No flow can exit through the bottom. -/
@[expose] public def routes (a : Fin 20 → Bool) (east down : ℕ → ℕ → Bool) : Prop :=
  (∀ r < 8, east r 19 = true) ∧ (∀ j < 20, down 7 j = false) ∧
  ∀ r < 8, ∀ j : Fin 20,
    (if r = 0 then a j else down (r - 1) j).toNat +
      (if j.val = 0 then 0 else (east r (j.val - 1)).toNat) =
        (east r j).toNat + (down r j).toNat ∧
    (east r j).toNat + (down r j).toNat ≤ 1

private def bit (a : Fin 20 → Bool) (j : ℕ) := a ⟨j % 20, by omega⟩

private theorem bit_at (a : Fin 20 → Bool) (j : Fin 20) : bit a j.val = a j := by
  simp [bit, Nat.mod_eq_of_lt j.isLt]

/-- Apply `Fin.sum_univ_eq_sum_range` to the twenty periodic input bits. -/
private theorem bit_total (a : Fin 20 → Bool) :
    ∑ j ∈ range 20, (bit a j).toNat = ∑ j, (a j).toNat := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (bit a j).toNat)]
  simp only [bit_at]

private theorem exits (a : Fin 20 → Bool) (east down : ℕ → ℕ → Bool) (h : routes a east down) :
    ∑ j, (a j).toNat = 8 := by
  let d := fun (r j : ℕ) => (if r = 0 then bit a j else down (r - 1) j).toNat
  let w := fun (r j : ℕ) => if j = 0 then 0 else (east r (j - 1)).toNat
  have row (r : ℕ) (hr : r < 8) (k : ℕ) (hk : k ≤ 20) :
      ∑ j ∈ range k, d r j = (∑ j ∈ range k, d (r + 1) j) + w r k := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hk' : k < 20 := hk
      have e : d r k + w r k = w r (k + 1) + d (r + 1) k := by
        simpa only [d, w, bit, Nat.mod_eq_of_lt hk', Nat.succ_ne_zero,
          ↓reduceIte, Nat.add_sub_cancel] using (h.2.2 r hr ⟨k, hk'⟩).1
      rw [sum_range_succ, sum_range_succ, ih hk'.le]
      omega
  have total (r : ℕ) (hr : r ≤ 8) :
      ∑ j ∈ range 20, d 0 j = (∑ j ∈ range 20, d r j) + r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have he : w r 20 = 1 := by change (east r 19).toNat = 1; rw [h.1 r hr]; rfl
      rw [ih (by omega), row r hr 20 le_rfl, he]
      omega
  have last : ∑ j ∈ range 20, d 8 j = 0 := by
    apply sum_eq_zero
    intro j hj
    change (down 7 j).toNat = 0
    exact Bool.toNat_eq_zero.mpr (h.2.1 j (mem_range.mp hj))
  rw [← bit_total]
  simpa [d] using (total 8 le_rfl).trans (by rw [last, zero_add])

/-- The array admits an integral routing precisely when exactly eight of its twenty
inputs are active. -/
public theorem routes_iff (a : Fin 20 → Bool) :
    (∃ east down, routes a east down) ↔ ∑ j, (a j).toNat = 8 := by
  constructor
  · rintro ⟨e, d, h⟩; exact exits a e d h
  intro h
  let count (k : ℕ) := ∑ j ∈ range k, (bit a j).toNat
  let east := fun r j => decide (8 ≤ count (j + 1) + r)
  let down := fun r j => bit a j && decide (count j + r + 1 < 8)
  have full : count 20 = 8 := (bit_total a).trans h
  refine ⟨east, down, ?_, ?_, ?_⟩
  · intro r _; exact decide_eq_true (by change 8 ≤ count 20 + r; omega)
  · intro j _; simp [down, show ¬count j + 7 + 1 < 8 by omega]
  intro r hr j
  have hl : count (j.val + 1) ≤ 8 := by
    rw [← full]
    exact sum_le_sum_of_subset_of_nonneg (range_mono j.isLt) (fun _ _ _ => Nat.zero_le _)
  have inc : count (j.val + 1) = count j.val + (a j).toNat := by
    unfold count; rw [sum_range_succ, bit_at]
  have west : (if j.val = 0 then 0 else (east r (j.val - 1)).toNat) =
      (decide (8 ≤ count j.val + r)).toNat := by
    split
    next hj => simp [hj, count, Nat.not_le_of_lt hr]
    next hj => simp [east, Nat.sub_add_cancel (show 1 ≤ j.val by omega)]
  rw [west]
  have above : (if r = 0 then a j else down (r - 1) j.val) =
      (a j && decide (count j.val + r < 8)) := by
    split
    next he =>
      rw [he, Nat.add_zero]
      cases ha : a j
      · simp
      · rw [ha] at inc
        simp only [Bool.toNat_true] at inc
        simp [show count j.val < 8 by omega]
    next he => simp only [down, bit_at, show count j.val + (r - 1) + 1 = count j.val + r by omega]
  rw [above]
  simp only [down, east, bit_at, inc]
  have indicator (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
    by_cases hp : p <;> simp [hp]
  cases ha : a j <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.true_and, Bool.false_and,
      indicator] <;> split_ifs <;> omega

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Array
