/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReverseHolderMinimizingTilt
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (w f g : I → ℝ) (hw : ∀ i, 0 < w i)
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) (mass : ∑ i, w i = 1)
    (norm : (∑ i, w i * g i ^ ((1 / 2 : ℝ) / (1 / 2 - 1))) = 1) :
    (∑ i, w i * f i ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) ≤ ∑ i, w i * f i * g i :=
  ((reverse_holder_minimizing_tilt w f hw hf mass (1 / 2) (by norm_num) (by norm_num)).2.2.2
    g hg norm).1
