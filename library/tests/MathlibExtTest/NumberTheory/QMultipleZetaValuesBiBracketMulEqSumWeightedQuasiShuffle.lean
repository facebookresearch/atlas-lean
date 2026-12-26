/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesBiBracketMulEqSumWeightedQuasiShuffle

/-!
# Tests for the bi-bracket product
-/

open MetaMathlibExt

example : biBracket [] * biBracket [(2, 1), (1, 2)] = biBracket [(2, 1), (1, 2)] := by
  simpa [weightedQuasiShuffle] using
    biBracket_mul_eq_sum_weightedQuasiShuffle [] [(2, 1), (1, 2)] (by simp) (by decide)

example : biBracket [(2, 1), (1, 2)] * biBracket [] = biBracket [(2, 1), (1, 2)] := by
  simpa [weightedQuasiShuffle] using
    biBracket_mul_eq_sum_weightedQuasiShuffle [(2, 1), (1, 2)] [] (by decide) (by simp)

example : biBracket [(1, 1)] * biBracket [(1, 2)] =
    biBracket [(1, 1), (1, 2)] + biBracket [(1, 2), (1, 1)] +
      (3 : ℚ) • (biBracket [(2, 3)] - biBracket [(1, 3)]) := by
  classical
  rw [biBracket_mul_eq_sum_weightedQuasiShuffle _ _ (by decide) (by decide)]
  rw [← Finsupp.linearCombination_apply]
  simp [weightedQuasiShuffle, map_add, smul_sub]
  change Finsupp.linearCombination ℚ biBracket
    ((biBracketDiamond (1, 1) (1, 2)).mapDomain (fun c => [c])) = _
  rw [Finsupp.linearCombination_mapDomain]
  norm_num [biBracketDiamond, biBracketLambda, bernoulli_one, map_add, map_smul,
    Function.comp_apply, smul_add, smul_smul, sub_eq_add_neg, ← add_smul, add_comm]
  rw [← neg_add, ← add_smul]
  norm_num
