/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.RemoveSmoothing

open Chebyshev PerronKernel Finset

#print axioms Chebyshev.exists_primeClassWeight_error
#print axioms PerronKernel.firstMean_support

example {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    2 * firstMean f 2 + (f 0 + f 1 + f 2) ≤ 3 * firstMean f 3 := by
  have h := firstMean_support (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) hf
  norm_num [← Nat.range_succ_eq_Icc_zero, sum_range_succ] at h
  exact h
