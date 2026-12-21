/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharedParityEstimateCovariance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1) (S : Finset (Fin 4)) :
    let est := fun (s : Fin 8 → BoolCube 4) => 𝔼 i, f (s i)*cubeChi 4 S (s i)
    (𝔼 s, (est s - boolFourierCoeff 4 f S)^2) = (1-boolFourierCoeff 4 f S^2)/8 := by
  simpa [sq] using shared_parity_estimate_covariance (m := 8) (by decide) f h S S
