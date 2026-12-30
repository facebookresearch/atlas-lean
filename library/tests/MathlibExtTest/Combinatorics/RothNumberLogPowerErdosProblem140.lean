/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RothNumberLogPowerErdosProblem140
import Mathlib.Tactic.NormNum

/-!
# Tests for logarithmic Roth number bounds

We specialize to exponent `3 / 2` and bound the cardinality of any progression-free subset
of `Finset.range N` with the same constant for every `N ≥ 2`.
-/

namespace MathlibExtTest.Combinatorics.RothNumberLogPowerErdosProblem140

open MathlibExt.Combinatorics.RothNumberLogPowerErdosProblem140Wanted

example : ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ A ⊆ Finset.range N, ThreeAPFree (A : Set ℕ) →
    (A.card : ℝ) ≤ K * N / Real.log N ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ := rothNumberLogPowerDecay_holds (3 / 2) (by norm_num)
  refine ⟨K, fun N hN A hA hfree => ?_⟩
  have hcard : A.card ≤ rothNumberNat N := hfree.le_addRothNumber hA
  exact (Nat.cast_le.mpr hcard).trans (hK N hN)

end MathlibExtTest.Combinatorics.RothNumberLogPowerErdosProblem140
