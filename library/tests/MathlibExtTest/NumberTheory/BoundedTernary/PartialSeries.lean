/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PartialSeries
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

example {f : ℕ → ℝ} (h : BoundedSums f 1) (N : ℕ) (hn : 3 ≤ N) :
    |series f 1 N - series f 1 3| ≤ 1/2 := by
  have ht := h.tail (by norm_num : (0 : ℝ) ≤ 1) hn
  norm_num at ht
  exact ht
