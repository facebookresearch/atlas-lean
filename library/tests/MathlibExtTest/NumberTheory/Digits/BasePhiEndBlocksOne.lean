/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiEndBlocksOne
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers

/-!
# Tests for Lucas–Wythoff end blocks ending in one
-/

open MetaMathlibExt
open scoped goldenRatio

namespace MathlibExtTest.NumberTheory.Digits.BasePhiEndBlocksOne

-- The shortest regular block is 101: the exclusions start at two intervening zeros.
example : ∃ r : ℤ, r ≤ 0 ∧ ∀ N : ℕ, 1 ≤ N →
    (N ∈ basePhiOccurrences 2 [1, 0, 1] ↔ (N : ℤ) ∈ beattySet 3 1 r) := by
  have h4 : IsBasePhiExpansion 4 {2, 0, -2} := by
    constructor
    · intro i hi hi'
      simp at hi hi'
      omega
    · have hp := BasePhiLucasPowers.pair_value 1
      norm_num [lucasNumber] at hp
      norm_num [basePhiValue]
      linarith
  apply basePhi_end_blocks_one_lucasWythoff.1 [1, 0, 1] (by decide) (by decide)
    (by decide) rfl
  · intro k _
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ]
  · intro k hk he
    have := congrArg List.length he
    simp at this
    omega
  · exact ⟨4, _, h4, by norm_num [HasDigitBlock]⟩

-- The term at index zero is needed for both zero runs, even when their lengths differ.
example : 1 ∈ basePhiOccurrences 2 [0, 0, 1] ∧ 1 ∈ basePhiOccurrences 3 [0, 0, 0, 1] := by
  obtain ⟨h, h', -⟩ := basePhi_end_blocks_one_lucasWythoff.2 1 le_rfl 1 le_rfl
  exact ⟨h.mpr ⟨0, by simp [generalizedBeatty]⟩, h'.mpr ⟨0, by simp [generalizedBeatty]⟩⟩

-- An extra leading one distinguishes the two parities: 1001 is impossible but 10001 occurs.
example : 8 ∉ basePhiOccurrences 3 [1, 0, 0, 1] ∧ 8 ∈ basePhiOccurrences 4 [1, 0, 0, 0, 1] := by
  obtain ⟨-, -, h, h'⟩ := basePhi_end_blocks_one_lucasWythoff.2 1 le_rfl 8 (by decide)
  have hf : ⌊φ⌋ = 1 := Int.floor_eq_iff.mpr
    ⟨by simpa using Real.one_lt_goldenRatio.le,
      by simpa [one_add_one_eq_two] using Real.goldenRatio_lt_two⟩
  exact ⟨h, h'.mpr ⟨1, le_rfl, by norm_num [generalizedBeatty, hf, lucasNumber]⟩⟩

end MathlibExtTest.NumberTheory.Digits.BasePhiEndBlocksOne
