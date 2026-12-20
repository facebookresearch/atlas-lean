/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnbiasedThresholdOffset

open BooleanCube Finset
open scoped BigOperators

-- The reverse implication needs no sign choice at a zero score: separation is strict.
example {n : ℕ} (f : BoolCube n → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1)
    (w : Fin n → ℝ) (s : ∀ x, 0 < f x * ∑ i, w i * cubeVal (x i)) : (𝔼 x, f x) = 0 :=
  (unbiased_threshold_no_offset f h w 0 (by simpa using s)).mpr s
