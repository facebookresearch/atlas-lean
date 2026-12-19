/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.VectorSignSumMoments
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := vector_sign_sum_moments (n := 2) (fun _ => (1 : ℝ))
