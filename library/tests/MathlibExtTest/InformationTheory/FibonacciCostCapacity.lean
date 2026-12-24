/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FibonacciCostCapacity
import Mathlib.Tactic

open Real Set InformationTheory

-- Fair bits waste time when one of the two possible symbols costs twice as much.
example : binEntropy (1/2)/(1+1/2) < log goldenRatio := by
  have h := fibonacci_cost_capacity.2 (1/2) ⟨by norm_num,by norm_num⟩
  refine lt_of_le_of_ne h.1 ?_; intro e
  have eq := h.2.mp e
  have ne := goldenRatio_ne_zero
  have s := (div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 ne)).mp eq
  nlinarith only [s,goldenRatio_sq,one_lt_goldenRatio]
