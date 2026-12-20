/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmallBiasQuadraticCounterexample
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

-- On two bits the inner product is one on just one of the four inputs before conditioning.
example : (𝔼 Y : Finset (Fin 1), 𝔼 x : BoolCube 1,
    if cubeChi 1 Y x = -1 then (1 : ℝ) else 0) = 1 / 4 := by
  have h := (small_bias_quadratic_counterexample (by decide : 0 < 1)).1
  convert h using 1; norm_num
