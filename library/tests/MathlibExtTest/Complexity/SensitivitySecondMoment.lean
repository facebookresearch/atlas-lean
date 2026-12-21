/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SensitivitySecondMoment

open BooleanCube Finset
open scoped BigOperators

-- For a single dictator the local sensitivity and the spectral degree are both one.
example {n : ℕ} (i : Fin n) : (𝔼 x : BoolCube n,
    (((univ.filter fun j => cubeVal (flipCoord x j i) ≠ cubeVal (x i)).card : ℝ)^2)) = 1 := by
  have h := sensitivity_second_moment (cubeChi n {i}) (cubeChi_eq_one_or_neg_one {i})
  simpa [boolFourierCoeff_cubeChi] using h
