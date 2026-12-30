/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.Lines

open MathlibExt.GroupTheory.TwoClosedSL Matrix Subgroup
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)

-- The index of the line stabilizer is the number of lines.
example : borel.index = 14 := by
  have h := borel.index_mul_card
  rw [card_borel, card_sl] at h
  omega

-- One nontrivial lower transvection suffices in the presence of the full upper group.
example (K : Subgroup S) (h : upper ≤ K)
    (ht : SpecialLinearGroup.transvection one_ne_zero (1 : ZMod 13) ∈ K) : K = ⊤ := by
  by_contra hn
  have hl := mem_borel.mp (le_borel_of_upper_le h hn ht)
  simp [SpecialLinearGroup.transvection_coe] at hl
