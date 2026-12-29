/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.AdditiveWalkDrift
import Mathlib.Tactic.NormNum

/-!
# Tests for drift on additive landscapes
-/

open Domains.Biology.PopulationGenetics.AdaptiveWalkDrift BooleanCube Real Matrix

namespace DomainsTest.Biology.PopulationGenetics.AdditiveWalkDrift

-- The two possible flips have different signs and magnitudes.
example : additiveLandscape ![2, 5] (flipCoord ![true, false] 0) -
      additiveLandscape ![2, 5] ![true, false] = -2 ∧
    additiveLandscape ![2, 5] (flipCoord ![true, false] 1) -
      additiveLandscape ![2, 5] ![true, false] = 5 := by
  simp [additiveLandscape_flip_sub]

-- An empty string has zero drift.
example (x : Fin 0 → Bool) : drift 2 1 (additiveLandscape 1) x = 0 := by
  simp [drift_equalEffects (by decide : 2 ≠ 0)]

-- At the peak the one-step change is negative, even though the hitting time is zero.
example (β : ℝ) : drift 2 β (additiveLandscape 1) ![true] < 0 := by
  have hp := pFix_pos (by decide : 2 ≠ 0) β 1
  have hone : additiveLandscape 1 ![true] = 1 := by simp [additiveLandscape_one]
  rw [drift_equalEffects (by decide), hone]
  norm_num
  exact mul_pos hp (exp_pos _)

-- Two sites, with the selection inequality attained exactly.
example (x : Fin 2 → Bool) :
    expectedHittingTime (weakMutationMatrix 2 (log 4 / 2) (additiveLandscape 1))
      {y | ∀ i, y i = true} x ≤ ENNReal.ofReal ((4 + 2 * log 3) / pFix 2 (log 4 / 2) 1) := by
  have h := expectedHittingTime_equalEffects_le (by decide) (N := 2) (by decide)
    (c := 2) (by norm_num) (β := log 4 / 2) (by norm_num; linarith) x
  norm_num at h ⊢
  exact h

end DomainsTest.Biology.PopulationGenetics.AdditiveWalkDrift
