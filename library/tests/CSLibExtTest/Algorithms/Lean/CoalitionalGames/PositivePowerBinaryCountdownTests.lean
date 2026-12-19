/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdown

/-! Kernel-checked fixtures for the binary countdown: the counter of `2 ^ 10`, its single
expensive decrement, the linear aggregate of a whole countdown, and the zero index. The expected
numbers are also produced by an independent simulation of the same counter. -/

open Cslib.Algorithms.Lean.CoalitionalGames
open Cslib.Algorithms.Lean.CoalitionalGames.BinaryCounter

namespace Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdownTests

#check @removeAtBin_ret
#check @removeAtBin_time_add_ones
#check @positivePowerCappedBin_ret_iff
#check @positivePowerCappedBin_time_add_ones
#check @bitChargeBin_le
#check @bitChargeBin_le_explicit

/-- The counter of `2 ^ 10`: ten zeros and a one, produced in `size (2 ^ 10) = 11` events. -/
example : (toBinTimed 1024).ret = List.replicate 10 false ++ [true] := by decide

example : (toBinTimed 1024).time = 11 := by decide

example : (toBinTimed 1024).time = Nat.size 1024 := toBinTimed_time 1024

/-- **One expensive decrement**: from `2 ^ 10` to `2 ^ 10 - 1`, ten borrows and one final bit,
eleven events, and the top bit is deleted. -/
example : (decTimed (toBinTimed 1024).ret).ret = List.replicate 10 true ∧
    (decTimed (toBinTimed 1024).ret).time = 11 := by decide

-- The next decrement is cheap: `1023 ↦ 1022` touches one bit.
example : (decTimed (List.replicate 10 true)).time = 1 := by decide

/-- **Linear aggregate**, `q = 1`-style list of `n = 1025` unit weights, removing position
`i = 2 ^ 10`: `i + 1 = 1025` zero tests and `2 i - ones(i) = 2047` decrement bit touches, `3072`
events, by the theorem. -/
example : (removeAtBin (List.replicate 1025 1) (toBinTimed 1024).ret).time = 3072 := by
  have h := removeAtBin_time_add_ones (List.replicate 1025 1) _ (toBinTimed_canonical 1024)
    (by rw [binVal_toBinTimed, List.length_replicate]; omega)
  rw [binVal_toBinTimed] at h
  have hones : ones (toBinTimed 1024).ret = 1 := by decide
  omega

-- The same total by kernel evaluation of the countdown itself.
example : (removeAtBin (List.replicate 1025 1) (toBinTimed 1024).ret).time = 3072 := by
  decide +kernel

-- It removes the last entry.
example : (removeAtBin (List.replicate 1025 1) (toBinTimed 1024).ret).ret =
    (1, List.replicate 1024 1) := by
  decide +kernel

-- The countdown charge `size i + 3 i + 1 - ones(i) = 3083` against the earlier
-- `(i + 1) · size n = 11275`.
example : (toBinTimed 1024).time +
    (removeAtBin (List.replicate 1025 1) (toBinTimed 1024).ret).time = 3083 ∧
    3083 < (1024 + 1) * Nat.size 1025 := by
  decide +kernel

/-- **Index zero**: the counter is empty, one zero test, no decrement. -/
example : (toBinTimed 0).ret = [] ∧
    (removeAtBin [7, 8, 9] (toBinTimed 0).ret).ret = (7, [8, 9]) ∧
    (removeAtBin [7, 8, 9] (toBinTimed 0).ret).time = 1 := by decide

-- A middle index, `i = 6 = 110₂`: zero tests 7, decrements 6 ↦ 5 (2 bits), 5 ↦ 4 (1), 4 ↦ 3 (3),
-- 3 ↦ 2 (1), 2 ↦ 1 (2), 1 ↦ 0 (1), 10 touches = 2 · 6 - 2.
example : (removeAtBin [0, 1, 2, 3, 4, 5, 6, 7] (toBinTimed 6).ret).ret =
      (6, [0, 1, 2, 3, 4, 5, 7]) ∧
    (removeAtBin [0, 1, 2, 3, 4, 5, 6, 7] (toBinTimed 6).ret).time = 17 := by decide

-- The binary removal returns what `removeAt` returns, with `removeAt`'s step count as its zero
-- tests.
example : (removeAtBin [0, 1, 2, 3, 4, 5, 6, 7] (toBinTimed 6).ret).ret =
    (removeAt [0, 1, 2, 3, 4, 5, 6, 7] 6).ret ∧
    (removeAt [0, 1, 2, 3, 4, 5, 6, 7] 6).time = 7 := by decide

/-- A non-canonical counter breaks the O(1) zero test: `[false]` has value `0` but is not empty,
and is rejected by `Canonical`. -/
example : binVal [false] = 0 ∧ ¬ Canonical [false] := by simp [binVal, Canonical]

/-! ### The explicit bound needs a positive quota -/

/-- At `w = [0]`, `q = 0`, `i = 0`: the capping comparison is charged `size 0 + size 0 = 0`, the
conversion of `0` takes `size 0 = 0` steps, the removal makes one zero test, and every later event
is charged `size (2 · 0) = 0`. The charge is `1`. -/
theorem bitChargeBin_zero_quota : bitChargeBin [0] 0 ⟨0, by decide⟩ = 1 := by
  unfold bitChargeBin
  rw [toBinTimed_time]
  simp only [Nat.mul_zero, Nat.size_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.zero_add]
  rfl

/-- The right-hand side of `bitChargeBin_le_explicit` is `0` there, so the hypothesis `0 < q`
cannot be dropped. -/
example : (([0] : List ℕ).map Nat.size).sum + 29 * ([0] : List ℕ).length * 0 * Nat.size 0 = 0 := by
  decide

example : ¬ bitChargeBin [0] 0 ⟨0, by decide⟩ ≤
    (([0] : List ℕ).map Nat.size).sum + 29 * ([0] : List ℕ).length * 0 * Nat.size 0 := by
  rw [bitChargeBin_zero_quota]
  decide

/-- The non-explicit bound still holds at `q = 0` in this case: its right-hand side is `4`. -/
example : bitChargeBin [0] 0 ⟨0, by decide⟩ ≤ (([0] : List ℕ).map Nat.size).sum +
    ([0] : List ℕ).length * Nat.size 0 + 4 * ([0] : List ℕ).length +
      (([0] : List ℕ).length + 3 + (7 * ([0] : List ℕ).length + 1) * 0) * Nat.size (2 * 0) := by
  rw [bitChargeBin_zero_quota]
  decide

end Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerBinaryCountdownTests
