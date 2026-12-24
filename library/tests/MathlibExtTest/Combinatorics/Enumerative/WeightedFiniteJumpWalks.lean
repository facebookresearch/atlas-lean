/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedFiniteJumpWalks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Enumerative.WeightedFiniteJumpWalks

open _root_.Combinatorics
open scoped BigOperators

private noncomputable def twoJumps : WeightedJumpSet where
  jumps := {-1, 1}
  down := 1
  up := 1
  down_pos := by decide
  up_pos := by decide
  isLeast_neg_down := by
    constructor
    · simp
    · intro j hj
      simp at hj
      rcases hj with rfl | rfl <;> norm_num
  isGreatest_up := by
    constructor
    · simp
    · intro j hj
      simp at hj
      rcases hj with rfl | rfl <;> norm_num
  weight j := if (j : ℤ) = 1 then 2 else 3
  weight_pos j := by split <;> norm_num

private noncomputable def up : twoJumps.jumps := ⟨1, by simp [twoJumps]⟩
private noncomputable def down : twoJumps.jumps := ⟨-1, by simp [twoJumps]⟩

private noncomputable def upDown : twoJumps.Walk 2 := ![up, down]
private noncomputable def downUp : twoJumps.Walk 2 := ![down, up]

-- The order of the same two increments changes the excursion condition but not the weight.
example : twoJumps.IsExcursion upDown := by
  constructor
  · intro k
    fin_cases k <;> norm_num [WeightedJumpSet.height, Finset.sum_filter,
      Fin.sum_univ_two, upDown, up, down]
  · norm_num [WeightedJumpSet.IsBridge, WeightedJumpSet.height, Finset.sum_filter,
      Fin.sum_univ_two, Fin.last, upDown, up, down]

example : twoJumps.IsBridge downUp ∧ ¬ twoJumps.IsMeander downUp := by
  constructor
  · norm_num [WeightedJumpSet.IsBridge, WeightedJumpSet.height, Finset.sum_filter,
      Fin.sum_univ_two, Fin.last, downUp, up, down]
  · intro h
    have h₁ := h (1 : Fin 3)
    norm_num [WeightedJumpSet.height, Finset.sum_filter, Fin.sum_univ_two,
      downUp, up, down] at h₁

example : twoJumps.walkWeight upDown = 6 ∧ twoJumps.walkWeight downUp = 6 := by
  have hu : twoJumps.weight up = 2 := by
    change (if (1 : ℤ) = 1 then (2 : ℝ) else 3) = 2
    norm_num
  have hd : twoJumps.weight down = 3 := by
    change (if (-1 : ℤ) = 1 then (2 : ℝ) else 3) = 3
    norm_num
  simp only [WeightedJumpSet.walkWeight, Fin.prod_univ_two]
  change twoJumps.weight up * twoJumps.weight down = 6 ∧
    twoJumps.weight down * twoJumps.weight up = 6
  rw [hu, hd]
  norm_num

-- The public series include the empty walk with weight one.
example (A : WeightedJumpSet) :
    PowerSeries.coeff 0 A.bridgeSeries = 1 ∧ PowerSeries.coeff 0 A.excursionSeries = 1 := by
  classical
  have hb (w : A.Walk 0) : A.IsBridge w := by
    simp [WeightedJumpSet.IsBridge, WeightedJumpSet.height]
  have he (w : A.Walk 0) : A.IsExcursion w := by
    exact ⟨fun k => by simp [WeightedJumpSet.height], hb w⟩
  simp [WeightedJumpSet.bridgeSeries, WeightedJumpSet.excursionSeries, WeightedJumpSet.bridgeWeight,
    WeightedJumpSet.excursionWeight, WeightedJumpSet.walkWeight, hb, he]

end MathlibExtTest.Combinatorics.Enumerative.WeightedFiniteJumpWalks
