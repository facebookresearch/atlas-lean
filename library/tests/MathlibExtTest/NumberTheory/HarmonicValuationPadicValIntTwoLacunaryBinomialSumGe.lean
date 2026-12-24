/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicValuationPadicValIntTwoLacunaryBinomialSumGe

/-!
# Tests for the valuation of lacunary binomial differences

Concrete instances exercise multiple summands, lacunary steps, and the logarithmic threshold.
-/

open MetaMathlibExt

example : (padicValNat 2 8 : ℤ) - Nat.log 2 4 + 1 ≤
    padicValInt 2 (∑ m ∈ Finset.Icc 1 (4 / 1),
      (((4 + 8).choose (1 * m) : ℤ) - ((4 : ℕ).choose (1 * m) : ℤ)) * 2 ^ (1 * m)) := by
  refine padicValInt_two_lacunary_binomial_sum_ge 1 1 4 8
    (by decide) (by decide) (by decide) (by decide) ?_
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by decide) (by decide),
    Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide)

example : (padicValNat 2 4 : ℤ) - Nat.log 2 6 + 2 ≤
    padicValInt 2 (∑ m ∈ Finset.Icc 1 (6 / 2),
      (((6 + 4).choose (2 * m) : ℤ) - ((6 : ℕ).choose (2 * m) : ℤ)) * 2 ^ (2 * m)) := by
  refine padicValInt_two_lacunary_binomial_sum_ge 2 2 6 4
    (by decide) (by decide) (by decide) (by decide) ?_
  rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by decide) (by decide),
    Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide)

example (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hN : 0 < N)
    (hv : Nat.log 2 a ≤ padicValNat 2 N) :
    (padicValNat 2 N : ℤ) - Nat.log 2 a + b ≤
      padicValInt 2 ((((a + N).choose a : ℤ) - 1) * 2 ^ b) := by
  simpa [Nat.div_self ha] using
    padicValInt_two_lacunary_binomial_sum_ge a b a N ha hb le_rfl hN hv
