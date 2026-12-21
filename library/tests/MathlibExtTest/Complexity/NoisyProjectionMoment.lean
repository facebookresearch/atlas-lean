/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyProjectionMoment
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (U : Finset (Finset (Fin n)))
    (hs : ∀ S ∈ U, S.card ≤ 1) :
    (𝔼 x, (∑ S ∈ U, boolFourierCoeff n f S * cubeChi n S x)^4) ≤
      144 * (𝔼 x, boolNoiseOp (1/2) f x ^ 4) := by
  have H := noisy_projection_moment f U hs (1/2) (by constructor <;> norm_num)
  dsimp only at H; norm_num at H; linarith
