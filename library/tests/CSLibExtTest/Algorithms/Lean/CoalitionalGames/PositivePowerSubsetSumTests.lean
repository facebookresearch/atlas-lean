/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.PositivePowerBitCost
import Mathlib.Tactic.NormNum

/-! Clients of the subset-sum decision `positivePower` and of its capped, bit-charged form:
a quota above the total weight, and the operand bound. -/

open Finset
open Cslib.Algorithms.Lean.CoalitionalGames
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

namespace Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSumTests

#check @positivePower
#check @positivePower_ret_iff
#check @positivePower_time_le
#check @positivePower_time_ge_powers_of_two
#check @positivePowerCapped_ret_iff
#check @capped_operands_lt
#check @bitCharge_le
#check @removeAt_of_length_le
#check @positivePower_ret_of_quota_zero
#check @not_capped_operands_lt_of_quota_zero

/-! ### Equal weights and a quota above the total -/

/-- `[5; 1, 1, 1]`: no coalition wins, nobody has power. -/
example (i : Fin ([1, 1, 1] : List ℕ).length) : (positivePower [1, 1, 1] 5 i).ret = false :=
  positivePower_ret_of_sum_lt _ _ (by norm_num) i (by decide)

example (i : Fin ([1, 1, 1] : List ℕ).length) :
    ¬ 0 < shapleyFormula (weightedGame ([1, 1, 1] : List ℕ).get 5 (by norm_num)) i := by
  rw [← positivePower_ret_iff _ _ (by norm_num), positivePower_ret_of_sum_lt _ _ (by norm_num) i
    (by decide)]
  decide

/-! ### Capping and the bit charge -/

/-- Capping `[10; 100, 3, 7]` at the quota gives `[10, 3, 7]`. -/
example : capWeights [100, 3, 7] 10 = [10, 3, 7] := by decide

/-- Player 1 (weight `3`) has the swing `{2}` (`7 < 10 ≤ 10`), so it has positive power. -/
theorem capped_example_pos : 0 < shapleyFormula
    (weightedGame ([100, 3, 7] : List ℕ).get 10 (by norm_num)) ⟨1, by decide⟩ := by
  rw [shapleyFormula_weightedGame_pos_iff_exists_coalition]
  refine ⟨{⟨2, by decide⟩}, ?_, ?_, ?_⟩ <;> decide

/-- Hence the capped decision answers `true`, by `positivePowerCapped_ret_iff`. -/
example : (positivePowerCapped [100, 3, 7] 10 ⟨1, by decide⟩).ret = true :=
  (positivePowerCapped_ret_iff _ _ (by norm_num) _).2 capped_example_pos

/-- Every capped weight of `[10; 100, 3, 7]` is at most the quota. -/
example : ∀ x ∈ capWeights [100, 3, 7] 10, x ≤ 10 :=
  (capped_operands_lt [100, 3, 7] 10 (by norm_num) ⟨1, by decide⟩).1

/-- The powers-of-two family: at least `2 ^ 10 - 1` counted events at `k = 10`. -/
example : 2 ^ 10 - 1 ≤ (positivePower (1 :: powersOfTwo 10) (2 ^ 10) ⟨0, by simp⟩).time :=
  positivePower_time_ge_powers_of_two 10

/-- The countdown counters are not covered by the `2 q` operand bound: with `q = 1` and `n = 5`
the counter `4` has more bits than `2 q`, which is why `bitCharge` charges them `size n`. -/
example : Nat.size (2 * 1) < Nat.size 4 := by decide

/-- Exact events of the capped procedure on `[10; 100, 3, 7]`, player `1`, from the theorem:
`3` capping comparisons, `2` countdown steps, the subset-sum events and `2` final events. -/
example : (positivePowerCapped [100, 3, 7] 10 ⟨1, by decide⟩).time =
    3 + 2 + (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum
      (otherWeights (capWeights [100, 3, 7] 10) (capEquiv [100, 3, 7] 10 ⟨1, by decide⟩))
        (10 - 1)).time + 2 :=
  positivePowerCapped_time _ _ _

/-! ### Domain boundaries -/

/-- An out-of-range position removes nothing: `removeAt [7] 1` is the junk value `(0, [7])`,
after one counted step. -/
example : (removeAt [7] 1).ret = (0, [7]) ∧ (removeAt [7] 1).time = 1 := by decide

example : (removeAt [7] 1).ret = (0, [7]) := (removeAt_of_length_le [7] 1 (by decide)).1

/-- On the empty list every position is out of range: `removeAt [] 3` is `(0, [])`, with no
counted step. -/
example : (removeAt [] 3).ret = (0, []) ∧ (removeAt [] 3).time = 0 := by decide

/-- A valid position is removed: `removeAt [7, 8] 1 = (8, [7])` after two counted steps. -/
example : (removeAt [7, 8] 1).ret = (8, [7]) ∧ (removeAt [7, 8] 1).time = 2 := by decide

/-- The degenerate quota `0` answers `true` for `w = [7]`, `i = 0`, although the interval
`[0 - 7, 0)` contains no natural number: the interval reading needs `q > 0`. -/
example : (positivePower [7] 0 ⟨0, by decide⟩).ret = true :=
  positivePower_ret_of_quota_zero _ _

example : ¬ ∃ z : ℕ, 0 - 7 ≤ z ∧ z < 0 := by
  rintro ⟨z, -, hz⟩
  exact Nat.not_lt_zero z hz

/-- The strict operand bound needs `q > 0`: at `q = 0` the saved sum `0` is not below `2 q`. -/
example : ∃ z ∈ (Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSumSums [3] (0 - 1)).ret,
    ¬ z < 2 * 0 :=
  not_capped_operands_lt_of_quota_zero [3]

end Cslib.Algorithms.Lean.CoalitionalGames.PositivePowerSubsetSumTests
