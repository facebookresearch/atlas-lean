/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PairedSquareNoiseLowerBound
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f g : BoolCube 3 → ℝ) := paired_square_noise_lower_bound f g ⟨1/2, by norm_num, by norm_num⟩
