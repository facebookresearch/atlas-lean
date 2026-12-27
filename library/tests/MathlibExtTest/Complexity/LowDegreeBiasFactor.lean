/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeBiasFactor
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : (3:ℝ)*Real.sqrt (1/2) ≤ Real.exp 1 := by
  have h := low_degree_bias_factor.1 (1/4) (by norm_num)
  norm_num at h
  convert h using 1; norm_num
