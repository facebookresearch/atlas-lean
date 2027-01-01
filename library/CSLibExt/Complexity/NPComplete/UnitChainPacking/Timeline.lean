/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Cost

/-!
# The forward guard schedule

For a common length `B ≥ 3`, the `P+1` bins start at intervals of `B-1` slots.
The guard skips the slot shared by each successive pair of bins. Together the
guard and the bins count every slot below the horizon twice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset

/-- Slot of guard job `k` for `P` cuts and bin length `B`.
For `B ≥ 3`, after its first job the guard skips a slot after every `B-2` jobs,
at most `P` times. -/
def guardSlot (P B k : ℕ) := k + min P ((k - 1) / (B - 2))

/-- Guard slots increase strictly, since the number of omissions is nondecreasing. -/
theorem guardSlot_steps (P B : ℕ) : Steps (guardSize P B) (guardSlot P B) := by
  intro k _
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self k)
    (min_le_min_left _ (Nat.div_le_div_right (by omega)))

/-- At every mark for bin length at least three the guard skips exactly one slot. -/
theorem guardSlot_mark {P B i : ℕ} (hb : 3 ≤ B) (hi : i < P) :
    guardSlot P B (mark B i + 1) = guardSlot P B (mark B i) + 2 := by
  let d := B - 2
  have hd : 0 < d := by unfold d; omega
  have h : (mark B i - 1) / d = i := by
    apply Nat.div_eq_of_lt_le
    · change i * d ≤ (i + 1) * d - 1
      rw [Nat.succ_mul]
      omega
    · change (i + 1) * d - 1 < (i + 1) * d
      rw [Nat.succ_mul]
      omega
  have h' : (mark B i + 1 - 1) / d = i + 1 := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_div_cancel _ hd
  unfold guardSlot
  rw [h, h', min_eq_right hi.le, min_eq_right hi]
  omega

/-- For `B ≥ 3` the forward guard earns the entire budget. -/
theorem guardSlot_reward (P : ℕ) {B : ℕ} (hb : 3 ≤ B) :
    reward P B (guardSlot P B) = budget P P := by
  apply sum_congr rfl
  intro i hi
  have h := guardSlot_mark hb (mem_range.mp hi)
  have hm := mark_lt B (mem_range.mp hi)
  have he := (guardSlot_steps P B).early (show mark B i < guardSize P B by omega)
  rw [show after B (guardSlot P B) i - before B (guardSlot P B) i = 1 by
    unfold after before
    omega, one_mul]

private theorem guard_split (P d : ℕ) (hd : 0 < d) (f : ℕ → ℕ) :
    (∑ k ∈ range (guardSize (P + 1) (d + 2)), f (guardSlot (P + 1) (d + 2) k)) + f (d + 1) =
      (∑ t ∈ range (d + 1), f t) +
        ∑ k ∈ range (guardSize P (d + 2)), f (d + 1 + guardSlot P (d + 2) k) := by
  have hs : guardSize (P + 1) (d + 2) = d + 1 + ((P + 1) * d + 1) := by
    simp only [guardSize, Nat.add_sub_cancel, Nat.succ_mul]
    omega
  have h₀ (k : ℕ) (hk : k ∈ range (d + 1)) : guardSlot (P + 1) (d + 2) k = k := by
    have := mem_range.mp hk
    simp [guardSlot, Nat.div_eq_of_lt (show k - 1 < d by omega)]
  have h₁ (k : ℕ) :
      guardSlot (P + 1) (d + 2) (d + 1 + k) = d + 1 + guardSlot P (d + 2) (k + 1) := by
    unfold guardSlot
    rw [Nat.add_sub_cancel d 2, show d + 1 + k - 1 = k + d by omega, Nat.add_sub_cancel,
      Nat.add_div_right _ hd]
    omega
  rw [hs, sum_range_add, sum_congr rfl (fun k hk => congrArg f (h₀ k hk))]
  unfold guardSize
  rw [Nat.add_sub_cancel, sum_range_succ' (fun k => f (d + 1 + guardSlot P (d + 2) k))]
  simp only [h₁, show guardSlot P (d + 2) 0 = 0 by simp [guardSlot], add_zero]
  omega

/-- With `B ≥ 3`, the guard and the `P+1` overlapping bins together use each slot
below the horizon twice, expressed as equality of sums against every function `f`. -/
theorem timeline (P : ℕ) {B : ℕ} (hb : 3 ≤ B) (f : ℕ → ℕ) :
    (∑ k ∈ range (guardSize P B), f (guardSlot P B k)) +
      (∑ i ∈ range (P + 1), ∑ k ∈ range B, f (i * (B - 1) + k)) =
      2 * ∑ t ∈ range (horizon P B), f t := by
  obtain ⟨d, rfl⟩ : ∃ d, B = d + 2 := ⟨B - 2, by omega⟩
  induction P generalizing f with
  | zero =>
    simp [horizon, guardSize, guardSlot, two_mul]
  | succ P ih =>
    have ht : horizon (P + 1) (d + 2) = d + 1 + horizon P (d + 2) := by
      simp only [horizon, guardSize, Nat.add_sub_cancel, Nat.succ_mul]
      omega
    have hi := ih (fun k => f (d + 1 + k))
    have hg := guard_split P d (by omega) f
    have hshift (i k : ℕ) : (i + 1) * (d + 2 - 1) + k = d + 1 + (i * (d + 2 - 1) + k) := by
      rw [Nat.succ_mul]
      omega
    rw [ht, sum_range_add f, sum_range_succ' (fun i =>
      ∑ k ∈ range (d + 2), f (i * (d + 2 - 1) + k))]
    simp only [hshift, zero_mul, zero_add]
    rw [sum_range_succ f (d + 1)]
    omega

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
