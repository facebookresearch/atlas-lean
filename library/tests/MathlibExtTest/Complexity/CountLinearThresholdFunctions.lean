/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountLinearThresholdFunctions

open BooleanCube Finset
open scoped BigOperators

-- The encoding yields at most 125 vectors of Chow parameters on two inputs.
example : Nat.card {f : BoolCube 2 → Bool // ∃ ℓ : BoolCube 2 → ℝ, MultilinearDegreeLE 2 ℓ 1 ∧
    ∀ x, 0 < cubeVal (f x) * ℓ x} ≤ 125 := count_linear_threshold_functions 2
