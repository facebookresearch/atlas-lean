/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AlmostPrimeIndexPrimeReciprocalSum

/-!
# Limit of the reciprocal sum for primes with almost prime indices
-/

open Filter Topology MetaMathlibExt

example : Tendsto (fun k : ℕ => ∑' n : almostPrimeIndexSet 1 [k], (1 : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Tendsto.atBot_div_const (by norm_num) (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := tsum_inv_primes_of_almostPrime_index_sub_one_isBigO.trans_tendsto h
  simpa using ht.add_const 1
