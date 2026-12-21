/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortNegativePrefixes
import Mathlib.Tactic.Linarith

/-!
# Tests for the first three negative digits in base phi
-/

open MetaMathlibExt
open scoped goldenRatio

-- The term at index zero is needed at the lower endpoint.
example : 2 ∈ basePhiOccurrences (-1) [0, 1, 0] := by
  apply (basePhi_short_negative_prefixes 2 (by decide)).2.2.2.2.2.1.mpr
  exact Or.inl (Or.inl ⟨0, by simp [generalizedBeatty]⟩)

-- At index one the two strips above the cut at 1 give distinct prefixes.
example : 5 ∈ basePhiOccurrences (-1) [1, 0, 0] ∧ 12 ∈ basePhiOccurrences (-1) [1, 0, 1] := by
  have hf : ⌊φ⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
  constructor
  · exact (basePhi_short_negative_prefixes 5 (by decide)).2.2.2.2.2.2.2.2.1.mpr
      ⟨1, le_rfl, by norm_num [generalizedBeatty, hf]⟩
  · exact (basePhi_short_negative_prefixes 12 (by decide)).2.2.2.2.2.2.2.2.2.mpr
      ⟨1, le_rfl, by norm_num [generalizedBeatty, hf]⟩

-- The first coefficient is 1, not 2: 6 is the term at index two with offset -1.
example : 6 ∈ basePhiOccurrences (-1) [0] := by
  have hf : ⌊(2 : ℝ) * φ⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;>
      nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two, Real.goldenRatio_sq]
  apply (basePhi_short_negative_prefixes 6 (by decide)).1.mpr
  exact Or.inl (Or.inl ⟨2, by decide, by norm_num [generalizedBeatty, hf]⟩)
