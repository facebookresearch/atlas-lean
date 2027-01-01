/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Board

/-!
# Direct access to the tiles of a sweep

Locate the two active lanes by the stage number. In the first half the gate
depends on the variable and in the second half all the gates are plain swaps.
Every other lane is a repetition of the same row of 64 tiles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- The periodic row of tiles in the passive lanes. -/
def laneAt (x : ℕ) :=
  (bus 64 (fun j => j == 32) (fun j => j == 32)).cell 0 (x % 64)

/-- The `n` parallel variable lanes agree with the periodic row at every
column `x < 64 * n`, for every row argument `y`. -/
theorem lanes_cell (n y x : ℕ) (hx : x < 64 * n) :
    (lanes 64 32 32 n).cell y x = laneAt x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [lanes, beside]
    change (if x < 64 then (bus 64 (fun j => j == 32) (fun j => j == 32)).cell y x
      else (lanes 64 32 32 n).cell y (x - 64)) = laneAt x
    by_cases h : x < 64
    · rw [ite_eq_left h]
      unfold laneAt
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [ite_eq_right h, ih _ (by omega)]
    unfold laneAt
    rw [show (x - 64) % 64 = x % 64 by omega]

private theorem copies_cell (n k y x : ℕ) (hx : x < 64 * n) :
    ((lanes 64 32 32 n).copies k).cell y x = laneAt x := by
  induction k generalizing y with
  | zero => exact lanes_cell n y x hx
  | succ k ih =>
    rw [copies, stack]
    dsimp only
    split
    · exact lanes_cell n y x hx
    · exact ih _

/-- Tile in a stage with its gate after j passive lanes. Only the local offsets
within the fixed gate are used to index its tiles. -/
def stageAt (j : ℕ) (p : Option Bool) (y x : ℕ) : Shape :=
  if x < 64 * j + 128 then
    if x < 64 * j then laneAt x else (gate p).cell (y % 109) ((x - 64 * j) % 128)
  else laneAt x

/-- For `y < 109` and `x < 64 * (j + k + 2)`, the two-lane gate and the periodic row
reproduce the stage with `j` lanes to the left and `k` to the right. -/
theorem stage_cell (j k : ℕ) (p : Option Bool) (y x : ℕ)
    (hy : y < 109) (hx : x < 64 * (j + k + 2)) :
    (stage j k p).cell y x = stageAt j p y x := by
  simp only [stage, beside, (straight_size j).1, (gate_size p).1, stageAt]
  split
  · split
    · exact copies_cell j 108 _ _ (by omega)
    · rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show x - 64 * j < 128 by omega)]
  rw [straight, copies_cell _ _ _ _ (by omega)]
  unfold laneAt
  rw [show (x - (64 * j + 128)) % 64 = x % 64 by omega]

/-- Stage number t and local row y select the tile in column x of the sweep
starting after j lanes with k variables remaining. -/
def sweepAt (p : ℕ → Option Bool) (j k t y x : ℕ) : Shape :=
  if t < k then stageAt (j + t) (p (j + t)) y x
  else if t = k then laneAt x else stageAt (j + (2 * k - t)) none y x

/-- Direct lookup agrees with the recursive sweep for every stage `t < 2 * k + 1`,
local row `y < 109`, and column `x < 64 * (j + k + 1)`. -/
theorem sweep_cell (p : ℕ → Option Bool) (j k t y x : ℕ)
    (ht : t < 2 * k + 1) (hy : y < 109) (hx : x < 64 * (j + k + 1)) :
    (sweep p j k).cell (109 * t + y) x = sweepAt p j k t y x := by
  induction k generalizing j t with
  | zero =>
    rw [show t = 0 by omega, sweep, sweepAt, ite_eq_right (by omega), ite_eq_left rfl]
    exact copies_cell _ _ _ _ hx
  | succ k ih =>
    simp only [sweep, stack, (stage_size j k (p j)).2, (sweep_size p (j + 1) k).2]
    split
    · rw [show t = 0 by omega, sweepAt, ite_eq_left (by omega), Nat.add_zero, Nat.mul_zero,
        Nat.zero_add]
      exact stage_cell j k _ _ _ hy (by omega)
    split
    · rw [show 109 * t + y - 109 = 109 * (t - 1) + y by omega,
        ih (j + 1) (t - 1) (by omega) (by omega)]
      unfold sweepAt
      rw [show j + 1 + (t - 1) = j + t by omega,
        show j + 1 + (2 * k - (t - 1)) = j + (2 * (k + 1) - t) by omega]
      split_ifs <;> first | rfl | omega
    · have he : t = 2 * (k + 1) := by omega
      rw [show 109 * t + y - 109 - 109 * (2 * k + 1) = y by omega, sweepAt,
        ite_eq_right (by omega), ite_eq_right (by omega), he, Nat.sub_self, Nat.add_zero]
      exact stage_cell j k _ _ _ hy (by omega)

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
