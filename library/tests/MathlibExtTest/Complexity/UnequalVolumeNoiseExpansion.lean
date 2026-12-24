/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnequalVolumeNoiseExpansion
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (A B : Finset (BoolCube 3)) (a b : ℝ) (ha : 0 ≤ a) (ba : b ≤ a) (lo : (1/2)*a ≤ b)
    (hA : (A.card:ℝ)/Fintype.card (BoolCube 3) = Real.exp (-(a^2)/2))
    (hB : (B.card:ℝ)/Fintype.card (BoolCube 3) = Real.exp (-(b^2)/2)) :=
  unequal_volume_noise_expansion A B a b (1/2) ha ba (by norm_num) (by norm_num) lo hA hB
