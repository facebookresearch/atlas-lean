/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoBitConvexCellExtremum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (f : ℝ → ℝ) (strict : StrictConvexOn ℝ Set.univ f) :
    let F := fun x : ℝ => f x+f (1/5-x)+f (2/5-x)+f (1-1/5-2/5+x)
    F 0 < F (1/5) := by
  intro F
  have h := two_bit_convex_cell_extremum (1/5) (2/5) (by norm_num) (by norm_num) (by norm_num)
  have mem : (0:ℝ)∈Set.Icc 0 (1/5) := ⟨le_rfl,by norm_num⟩
  exact (h.2.1 f strict.convexOn 0 mem).lt_of_ne
    (fun e => (by norm_num : (0:ℝ)≠1/5) ((h.2.2 f strict 0 mem).mp e))
