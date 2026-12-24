/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AsymmetricBitEntropyContraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set Real

example (c : ℝ) (bound : ∀ x∈Ioo (0:ℝ) 1,∀ y∈Ioo (0:ℝ) 1,
    let m := fun p : ℝ => 1/5+(3/5-1/5)*p
    let K := fun p q : ℝ => p*log (p/q)+(1-p)*log ((1-p)/(1-q))
    K (m x) (m y)≤c*K x y) : 0<c := by
  have h := (asymmetric_bit_entropy_contraction (1/5) (3/5) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 bound
  exact lt_of_lt_of_le (by positivity) h
