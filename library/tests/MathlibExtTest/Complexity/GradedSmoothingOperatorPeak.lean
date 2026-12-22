/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GradedSmoothingOperatorPeak
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example (m : ℕ) (hm : 0 < m) :
    let g := fun k : ℕ => (k:ℝ)^m*((1/2:ℝ)^m)^k
    g 2 = g 1 := by
  have h := (graded_smoothing_operator_peak (1/2) (by constructor <;> norm_num) m hm).2.2
  dsimp only
  norm_num at h ⊢
  exact h
