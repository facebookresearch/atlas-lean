/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
import Mathlib.Tactic.Simproc.Factors

/-!
# Tests for the Korselt criterion for signature Carmichael numbers

Concrete instances exercise mixed signs, positive signs, negative signs, signature order, and
squarefreeness.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 3 (`integers-2026-A102-thm-3`).
-/

namespace MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff

open MetaMathlibExt

example : IsSignatureCarmichael [-1, 1] 15 := by
  exact (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList])

example : IsSignatureCarmichael [-1, 1, -1] 105 := by
  exact (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList])

example : IsSignatureCarmichael [1, 1, 1] 561 := by
  exact (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList])

example : IsSignatureCarmichael [-1, -1, -1] 399 := by
  exact (isSignatureCarmichael_iff (by simp) (by decide) (by decide)).mpr
    (by norm_num [Nat.squarefree_iff_nodup_primeFactorsList])

example : ¬ IsSignatureCarmichael [1, -1] 15 := by
  rw [isSignatureCarmichael_iff (by simp) (by decide) (by decide)]
  norm_num [Nat.squarefree_iff_nodup_primeFactorsList]

example :
    (∀ pe ∈ (45 : ℕ).primeFactorsList.zip ([-1, -1, 1] : List ℤ),
      ((pe.1 : ℤ) - pe.2) ∣ ((45 : ℤ) - ([-1, -1, 1] : List ℤ).prod)) ∧
    ¬ IsSignatureCarmichael [-1, -1, 1] 45 := by
  constructor
  · norm_num [Nat.squarefree_iff_nodup_primeFactorsList]
  · rw [isSignatureCarmichael_iff (by simp) (by decide) (by decide)]
    norm_num [Nat.squarefree_iff_nodup_primeFactorsList]

end MathlibExtTest.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff
