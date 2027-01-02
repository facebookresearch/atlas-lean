/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformMaximumConfidenceWidth
import Mathlib.Tactic

open InformationTheory MeasureTheory

-- With M the maximum of two independent uniform observations on [0,θ], θ > 0, and width M,
-- [M,2M] has coverage 3/4. Sliding to [2M,3M] drops coverage to 5/36, though both intervals
-- have the same realized width.
example : let C := fun a : ℝ => ∫ u in (1/(a+1))..(1/a), (2:ℝ)*u
    IsGreatest (C '' Set.Ici 1) (3/4) ∧ C 2 = 5/36 := by
  intro C
  have h := isGreatest_integral_pow 1 1 (by norm_num)
  have top := h.1; have lower := (h.2 2 (by norm_num)).1
  norm_num only [Nat.cast_one,one_pow,pow_one] at top lower
  constructor
  · convert top using 1
  · convert lower using 1; norm_num [C]
