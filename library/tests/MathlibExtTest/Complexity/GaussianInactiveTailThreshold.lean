/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianInactiveTailThreshold
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (gaussian_inactive_tail_threshold (r := 1/2) (c := 1/4)
  ⟨by norm_num,by norm_num⟩ (by norm_num)).2
