/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThirdMomentReplacementBudget
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Bool → Fin 2 → ℝ) := third_moment_replacement_budget
  (fun _ : Bool => (1/2:ℝ)) (by intro; norm_num) X
