/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumCentralBinomDivChooseMulCentralBinomMulSq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the shifted central binomial series

The shifts `0`, `1`, and `2` give explicit logarithmic evaluations, including one and two
terms in the finite correction sum.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of Nörlund*,
  INTEGERS 25 (2025), Article A18 (primary text: arXiv:2410.22343), Corollary 2, identity (20).
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumCentralBinomDivChooseMulCentralBinomMulSq

example :
    ∑' n : ℕ, (n.centralBinom : ℝ) /
        (((n + 1).centralBinom : ℝ) * ((n : ℝ) + 1) ^ 2) = Real.log 2 := by
  simpa [Nat.centralBinom] using
    MetaMathlibExt.tsum_centralBinom_div_choose_mul_centralBinom_mul_sq 0

example :
    ∑' n : ℕ, (n.centralBinom : ℝ) /
        (((n : ℝ) + 1) * ((n + 2).centralBinom : ℝ) * ((n : ℝ) + 2) ^ 2) =
      (1 - Real.log 2) / 6 := by
  have hc1 : Nat.centralBinom 1 = 2 := by decide
  have hc2 : Nat.centralBinom 2 = 6 := by decide
  have ht := MetaMathlibExt.tsum_centralBinom_div_choose_mul_centralBinom_mul_sq 1
  norm_num [Finset.sum_range_succ, harmonic_succ, hc1, hc2] at ht
  convert ht using 1 <;> ring_nf

example :
    ∑' n : ℕ, (n.centralBinom : ℝ) /
        (((n + 2).choose 2 : ℝ) * ((n + 3).centralBinom : ℝ) * ((n : ℝ) + 3) ^ 2) =
      (2 * Real.log 2 - 1) / 60 := by
  have hc1 : Nat.centralBinom 1 = 2 := by decide
  have hc2 : Nat.centralBinom 2 = 6 := by decide
  have hc3 : Nat.centralBinom 3 = 20 := by decide
  have ht := MetaMathlibExt.tsum_centralBinom_div_choose_mul_centralBinom_mul_sq 2
  norm_num [Finset.sum_range_succ, harmonic_succ, hc1, hc2, hc3] at ht
  convert ht using 1 <;> ring_nf

end MathlibExtTest.Analysis.NorlundSeriesTsumCentralBinomDivChooseMulCentralBinomMulSq
