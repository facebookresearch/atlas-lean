/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Harmonic.BlockOvershoot
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Filter MathlibExt.NumberTheory.HarmonicBlockOvershootErdosProblem314Wanted

-- The last term in the first block starting at 2 is 1/4, not 1/3.
example : blockOvershoot 2 = 1 / 12 := by
  have h4 : 1 ≤ harmonicBlock 2 4 := by norm_num [harmonicBlock, Finset.sum_Icc_succ_top]
  have hend : leastBlockEnd 2 = 4 := by
    refine le_antisymm (Nat.sInf_le h4) (le_of_not_gt ?_)
    intro h
    change leastBlockEnd 2 < 4 at h
    have hm : 1 ≤ harmonicBlock 2 (leastBlockEnd 2) :=
      Nat.sInf_mem (show {m | 1 ≤ harmonicBlock 2 m}.Nonempty from ⟨4, h4⟩)
    generalize leastBlockEnd 2 = k at h hm
    interval_cases k <;> norm_num [harmonicBlock, Finset.sum_Icc_succ_top] at hm
  rw [blockOvershoot, hend]
  norm_num [harmonicBlock, Finset.sum_Icc_succ_top]

example (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ n ≥ N, (n : ℝ) ^ 2 * blockOvershoot n < δ :=
  Filter.frequently_atTop.mp (liminfSquaredOvershootZero_holds δ hδ) N
