/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BLRRejectionNearParity
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

-- Negating the target parity has distance one; the lower bound then forces universal rejection.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (S : Finset (Fin n))
    (h : boolDist f (cubeChi n S) = 1) : blrAcceptProb f ≤ 0 := by
  have bound := blr_reject_ge_cubic f hf S
  dsimp only at bound
  rw [h] at bound
  linarith
