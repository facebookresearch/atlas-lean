/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LargePartyVoting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting
open MathlibExt.GameTheory.LargePartyVoting

private abbrev TestOrder (m : ℕ) := Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)

/-! ### `m = 3`: Example 294.1 -/

-- For `m = 3` the game is `[3; 2, 1, 1, 1]`, Example 294.1 with the large party first.
example : largePartyGame 3 (by norm_num) = weightedGame ![2, 1, 1, 1] 3 (by norm_num) := by
  rw [largePartyGame]
  congr 1
  funext i
  revert i
  decide

-- The large party has power `1/2` and each small party `1/6`.
example : shapleyFormula (largePartyGame 3 (by norm_num)) 0 = 1 / 2 := by
  rw [shapleyFormula_largePartyGame_zero]
  norm_num

example (k : Fin 3) : shapleyFormula (largePartyGame 3 (by norm_num)) k.succ = 1 / 6 := by
  rw [shapleyFormula_largePartyGame_succ]
  norm_num

-- Mistake: power is not the seat share. The large party holds `2/5` of the seats.
example : shapleyFormula (largePartyGame 3 (by norm_num)) 0 ≠ 2 / 5 := by
  rw [shapleyFormula_largePartyGame_zero]
  norm_num

/-! ### Independent pivot counts by enumeration -/

-- For `m = 3`, enumerating all `24` orders of `[3; 2, 1, 1, 1]` finds the large party pivotal in
-- `12`, which is `4! − 2 · 3!`.
example : ((univ : Finset (TestOrder 3)).filter fun e =>
    ∑ j ∈ predecessors e 0, largePartyWeights 3 j < 3 ∧
      3 ≤ ∑ j ∈ predecessors e 0, largePartyWeights 3 j + largePartyWeights 3 0).card = 12 := by
  decide +kernel

-- For `m = 2` every party has one seat and the quota is `2`: this is `[2; 1, 1, 1]`, and the
-- enumeration of its `6` orders finds party `0` pivotal in `2`, matching `(m − 1)/(m + 1) = 1/3`.
example : largePartyGame 2 (by norm_num) = weightedGame ![1, 1, 1] 2 (by norm_num) := by
  rw [largePartyGame]
  congr 1
  funext i
  revert i
  decide

example : ((univ : Finset (TestOrder 2)).filter fun e =>
    ∑ j ∈ predecessors e 0, largePartyWeights 2 j < 2 ∧
      2 ≤ ∑ j ∈ predecessors e 0, largePartyWeights 2 j + largePartyWeights 2 0).card = 2 := by
  decide +kernel

example : shapleyFormula (largePartyGame 2 (by norm_num)) 0 = 1 / 3 := by
  rw [shapleyFormula_largePartyGame_zero]
  norm_num

/-! ### `m = 1` and the order positions -/

-- With `m = 1` the large party has no seat and no power.
example : shapleyFormula (largePartyGame 1 (by norm_num)) 0 = 0 := by
  rw [shapleyFormula_largePartyGame_zero]
  norm_num

-- With `m = 1`, enumerate the two orders independently: none makes the weightless voter pivotal.
example : ((univ : Finset (TestOrder 1)).filter fun e =>
    ∑ j ∈ predecessors e 0, largePartyWeights 1 j < 1 ∧
      1 ≤ ∑ j ∈ predecessors e 0, largePartyWeights 1 j + largePartyWeights 1 0).card = 0 := by
  decide +kernel

example : (pivotalOrders (largePartyGame 1 (by norm_num)) 0).card = 0 := by
  rw [card_pivotalOrders_largePartyGame]
  decide

example : shapleyFormula (largePartyGame 1 (by norm_num)) (1 : Fin 2) = 1 := by
  have h := shapleyFormula_largePartyGame_succ (m := 1) (by decide) 0
  norm_num at h
  exact h

-- This client needs only the explicit order type, not a production shorthand.
example {m : ℕ} (hm : 0 < m) (e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)) :
    IsPivotal (largePartyGame m hm) ↑(predecessors e 0) 0 ↔
      0 < (e.symm 0 : ℕ) ∧ (e.symm 0 : ℕ) < m :=
  isPivotal_largePartyGame_iff hm e

-- Party `0` in first position is not pivotal.
example (e : TestOrder 3) (h : (e.symm 0 : ℕ) = 0) :
    ¬ IsPivotal (largePartyGame 3 (by norm_num)) ↑(predecessors e 0) 0 := by
  rw [isPivotal_largePartyGame_iff]
  omega

-- Party `0` in last position is not pivotal, and in position `1` it is.
example (e : TestOrder 3) (h : (e.symm 0 : ℕ) = 3) :
    ¬ IsPivotal (largePartyGame 3 (by norm_num)) ↑(predecessors e 0) 0 := by
  rw [isPivotal_largePartyGame_iff]
  omega

example (e : TestOrder 3) (h : (e.symm 0 : ℕ) = 1) :
    IsPivotal (largePartyGame 3 (by norm_num)) ↑(predecessors e 0) 0 := by
  rw [isPivotal_largePartyGame_iff]
  omega

-- The pivot count for `m = 3`: `4! − 2 · 3! = 12`.
example : (pivotalOrders (largePartyGame 3 (by norm_num)) 0).card = 12 := by
  rw [card_pivotalOrders_largePartyGame]
  decide
