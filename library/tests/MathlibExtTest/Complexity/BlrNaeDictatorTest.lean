/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BlrNaeDictatorTest

open BooleanCube Finset
open scoped BigOperators

-- Perfect acceptance forces exact agreement (distance zero) with a coordinate.
example {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (h : (blrAcceptProb f + (1 - naeReject f)) / 2 = 1) :
    ∃ i, boolDist f (fun x => cubeVal (x i)) ≤ 0 := by
  apply blr_nae_dictator_test.2 f hf 0 le_rfl zero_le_one
  simpa using h.ge
