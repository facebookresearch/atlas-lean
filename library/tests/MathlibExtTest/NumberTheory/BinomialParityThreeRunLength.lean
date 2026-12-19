/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinomialParitySum

open MetaMathlibExt

-- The empty expansion gives the empty product, and only k = 0 contributes.
example : ((∑ k ∈ Finset.range (0 + 1), ((3 * k).choose k * (0 : ℕ).choose k) % 2 : ℕ) : ℤ) =
    runLengthTransform (fun i => (Nat.fib (i + 2) : ℤ)) 0 := by
  rw [runLengthTransform_zero]
  decide

-- The sum over k and the product of the two factors for 1011 both evaluate to six.
example : ((∑ k ∈ Finset.range (11 + 1), ((3 * k).choose k * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) =
      6 ∧ runLengthTransform (fun i => (Nat.fib (i + 2) : ℤ)) 11 = 6 := by
  rw [runLengthTransform_eleven]
  decide

-- Client check: use the theorem to recover the independently computed run product.
example : ((∑ k ∈ Finset.range (11 + 1), ((3 * k).choose k * (11 : ℕ).choose k) % 2 : ℕ) : ℤ) =
    6 := by
  rw [runLengthTransform_choose_three_mul_fib, runLengthTransform_eleven]
  decide
