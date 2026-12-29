/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionalCountBitRepulsion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability

example (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    -(u*v/(u+v)^2)<0 := by
  obtain ⟨_,eq,negative⟩ := layer_coefficient_cross_term_neg [] (by simp) u v hu hv 0 (by simp)
  rw [eq] at negative; simpa [List.foldr, neg_div] using negative
