/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Floor
import MathlibExt.NumberTheory.LSeries.ZudilinCancellation

/-!
# Tests for Zudilin’s cancellation floor minimum
-/

open Zudilin

-- The smallest admissible q, with η₀ = 15 and ηⱼ = j for 1 ≤ j ≤ 7.
private def params : Parameters where
  q := 7
  η j := if j = 0 then 15 else j
  hq := le_rfl
  odd := ⟨3, rfl⟩
  positive j _ := by split <;> omega
  mono := by
    rintro i ⟨hi, _⟩ j ⟨hj, _⟩ hij
    dsimp only
    split_ifs <;> omega
  lt_half := by decide

private lemma firstBlock : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
private lemma secondBlock : Finset.Icc 4 7 = ({4, 5, 6, 7} : Finset ℕ) := by decide

example : floorSum params (-1 / 4) 0 = 6 := by
  norm_num [floorSum, params, firstBlock, secondBlock, Finset.sum_insert]

-- The minimum is attained away from zero.
example : floorSum params (1 / 8) 0 = 3 := by
  norm_num [floorSum, params, firstBlock, secondBlock, Finset.sum_insert]

example : floorMinimum params (1 / 8) = 0 := by
  have hz : floorSum params (1 / 8) (15 / 16) = 0 := by
    norm_num [floorSum, params, firstBlock, secondBlock, Finset.sum_insert]
  obtain ⟨⟨y, _, hy⟩, hmin⟩ := isLeast_floorMinimum params (1 / 8)
  refine le_antisymm (hmin ⟨15 / 16, ?_, hz⟩) ?_
  · norm_num [Set.mem_Ico]
  · rw [← hy]
    exact (floorSum_mem_Icc _ _ _).1
