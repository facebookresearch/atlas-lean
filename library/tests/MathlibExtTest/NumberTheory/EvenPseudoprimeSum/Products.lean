/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Products

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset

example (s : Finset ℕ) (h : ∀ n ∈ s, n ∈ Nat.factoredNumbers {3}) :
    (∑ n ∈ s, 1 / (n : ℝ)) ≤ 3 / 2 := by
  apply (product_iff (t := {3}) (by simp [Nat.prime_three]) _).mp _ s h
  norm_num

example (s : Finset ℕ) (h : ∀ n ∈ s, n ∈ Nat.factoredNumbers ∅) :
    (∑ n ∈ s, 1 / (n : ℝ)) ≤ 1 := by
  exact (product_iff (t := ∅) (by simp) _).mp (by simp) s h

end MathlibExt.NumberTheory.EvenPseudoprimeSum
