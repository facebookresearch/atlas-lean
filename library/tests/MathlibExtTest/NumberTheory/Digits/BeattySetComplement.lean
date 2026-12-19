/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BeattySetComplement
import Mathlib.Tactic.NormNum

/-!
# The Wythoff partition shifted by two

For $p = 0$, $q = 1$ and $r = -2$ the full sequence starts at $-1$. Its lower Wythoff
subsequence starts at $-1$ and the complement starts at $0$, not at the shift $-2$.
-/

open scoped goldenRatio
open MetaMathlibExt

example : beattySet 0 1 (-2) \ beattySet 1 0 (-2) = beattySet 1 1 (-2) := by
  have hsub : beattySet 1 0 (-2) ⊆ beattySet 0 1 (-2) := by
    rintro x ⟨n, hn, rfl⟩
    refine ⟨⌊(n : ℝ) * φ⌋₊, Nat.le_floor ?_, ?_⟩
    · rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) Real.one_lt_goldenRatio.le
    · simp [generalizedBeatty, Int.natCast_floor_eq_floor (by positivity : 0 ≤ (n : ℝ) * φ)]
  simpa using beattySet_complement_of_lowerWythoff 0 1 (-2) (by norm_num) (by norm_num)
    _ _ Set.disjoint_sdiff_right (Set.union_sdiff_cancel hsub) (by norm_num)

example : (-2 : ℤ) ∉ beattySet 0 1 (-2) := by
  rintro ⟨n, hn, h⟩
  simp only [generalizedBeatty, zero_mul, one_mul, zero_add] at h
  omega
