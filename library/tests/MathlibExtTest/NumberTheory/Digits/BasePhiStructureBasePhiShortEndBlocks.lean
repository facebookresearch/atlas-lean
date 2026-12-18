/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks

/-!
# Tests for the short end blocks of base phi expansions

The general form `MetaMathlibExt.basePhi_short_end_blocks_iff` also covers `N = 0`, which the
page's statement excludes: the empty expansion of `0` has the digits `0, 0, 0` at positions
`1, 0, -1`, and `0` is the term of `V₀(1, 2, 0)` at `n = 0`, but no term of `V₀(1, 2, 1)`.
The end blocks ending in `0` need `N ≥ 1`: `0` has the digit `0` at position `0` but is not a
term of `V(-1, 3, 0)`.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks

open MetaMathlibExt

open scoped goldenRatio

/-- Every term $\lfloor n\varphi \rfloor + 2n + 1$ of $V_0(1, 2, 1)$ is positive. -/
private theorem generalizedBeatty_one_two_one_pos (n : ℕ) : 0 < generalizedBeatty 1 2 1 n := by
  have : (0 : ℤ) ≤ ⌊(n : ℝ) * φ⌋ := Int.floor_nonneg.mpr (by positivity)
  simp only [generalizedBeatty]
  omega

/-- No base phi expansion of $0$ has the digit $1$ at position $0$, by the general form at
$N = 0$. -/
example : 0 ∉ basePhiOccurrences 0 [1] := by
  rw [(basePhi_short_end_blocks_iff 0).1]
  rintro ⟨n, hn⟩
  have := generalizedBeatty_one_two_one_pos n
  push_cast at hn
  omega

/-- The expansion of $0$ has the digits $0, 0, 0$ at positions $1, 0, -1$, by the general form at
$N = 0$: $0$ is the term of $V_0(1, 2, 0)$ at $n = 0$. -/
example : 0 ∈ basePhiOccurrences 1 [0, 0, 0] :=
  (basePhi_short_end_blocks_iff 0).2.2.1.mpr ⟨0, by simp [generalizedBeatty]⟩

/-- At $N = 0$ the end block $0$ occurs, through the empty expansion, but $0$ is not a term of
$V(-1, 3, 0)$: the hypothesis $N \ge 1$ of the end blocks ending in $0$ is needed. -/
example : 0 ∈ basePhiOccurrences 0 [0] ∧ (0 : ℤ) ∉ beattySet (-1) 3 0 := by
  refine ⟨⟨∅, isBasePhiExpansion_zero, by simp [HasDigitBlock]⟩, ?_⟩
  rintro ⟨n, hn, h⟩
  have h1 : ⌊(n : ℝ) * φ⌋ ≤ 2 * n := by
    rw [Int.floor_le_iff]
    push_cast
    nlinarith [Real.goldenRatio_lt_two]
  simp only [generalizedBeatty] at h
  omega

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiShortEndBlocks
