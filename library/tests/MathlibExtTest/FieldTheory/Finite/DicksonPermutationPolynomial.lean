/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.DicksonPermutationPolynomial

open Polynomial MetaMathlibExt

example {n : ℕ} (hn : 0 < n) : (dickson 2 (0 : GaloisField 2 1) n).IsPermutationPolynomial := by
  rw [isPermutationPolynomial_dickson_two_zero_iff_coprime (by decide) hn]
  exact Nat.coprime_one_right n

example : (dickson 2 (0 : GaloisField 2 2) 2).IsPermutationPolynomial := by
  rw [isPermutationPolynomial_dickson_two_zero_iff_coprime (by decide) (by decide)]
  decide

example : ¬(dickson 2 (0 : GaloisField 2 2) 3).IsPermutationPolynomial := by
  rw [isPermutationPolynomial_dickson_two_zero_iff_coprime (by decide) (by decide)]
  decide
