/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PositiveCubeConvolutionRoots
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (K H : BoolCube n → ℝ) (eq : boolConv H H = K) (S : Finset (Fin n)) :
    0 ≤ boolFourierCoeff n K S := by
  have h := positive_cube_convolution_roots K
  exact h.2.1.mp (h.1.mpr ⟨H,eq⟩) S
