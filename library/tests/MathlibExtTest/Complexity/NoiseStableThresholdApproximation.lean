/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStableThresholdApproximation

open BooleanCube Finset
open scoped BigOperators

-- At flip rate one half the degree budget is two.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∃ p : BoolCube n → ℝ, MultilinearDegreeLE n p 2 ∧
      boolDist f (fun x => if 0 ≤ p x then 1 else -1) ≤ 3 * ((1 - boolNoiseStab 0 f) / 2) := by
  simpa using exists_threshold_of_noiseSensitivity f hf (δ := 1 / 2) (by norm_num) (le_refl _)
