/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeConvolutionEndpointEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (h : BoolCube n → ℝ) (C : ℝ) (sm : C < 𝔼 x,h x^2) :
    ¬ ∀ f : BoolCube n → ℝ,(𝔼 x,boolConv f h x^2) ≤ C*(𝔼 x,|f x|)^2 := by
  exact fun v => sm.not_ge ((cube_convolution_endpoint_energy h).1 C |>.mp v)
