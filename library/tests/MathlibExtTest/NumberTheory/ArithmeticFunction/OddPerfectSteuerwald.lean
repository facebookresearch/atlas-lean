/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSteuerwald

-- Check the public statement.
example (N : ℕ) (hodd : Odd N) (hperf : N.Perfect) :
    ∃ p ∈ N.primeFactors, Even (N.factorization p) ∧ N.factorization p ≠ 2 :=
  MetaMathlibExt.oddPerfect_exists_even_factorization_ne_two N hodd hperf
