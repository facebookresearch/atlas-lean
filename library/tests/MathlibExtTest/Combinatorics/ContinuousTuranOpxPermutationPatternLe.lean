/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxPermutationPatternLe
import Mathlib.Tactic.NormNum

/-!
# Tests for the permutation-pattern area bound

The same constants work for an empty pattern and a decreasing pair at the gap limit.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxPermutationPatternLe

open MetaMathlibExt

example : ∃ C K : ℝ, ∀ n : ℕ, opx n ∅ ≤ K * n ∧
    opx n {(0, 1), (1, 0)} ≤ K * (2 : ℝ) ^ (C * 2) * n := by
  obtain ⟨C, hC⟩ := opx_permutation_pattern_le
  obtain ⟨K, hK⟩ := hC 1 zero_lt_one
  refine ⟨C, K, fun n => ⟨?_, ?_⟩⟩
  · simpa using hK ∅ (by simp) (by simp) (by simp) (by simp) n
  · have h := hK {(0, 1), (1, 0)} (by norm_num [Set.InjOn]) (by norm_num [Set.InjOn])
      (by norm_num) (by norm_num) n
    simpa using h

end MathlibExtTest.Combinatorics.ContinuousTuranOpxPermutationPatternLe
