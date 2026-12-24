/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectHBCAdmissibleOddPerfectExistsSixLeFactorizationOfLt

open MetaMathlibExt

example (N : ℕ) (ho : Odd N) (hp : N.Perfect) (hlt : N < 10 ^ 9118) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ^ 6 ∣ N := by
  obtain ⟨p, hm, he⟩ := oddPerfect_exists_six_le_factorization_of_lt N ho hp hlt
  obtain ⟨hpr, hd, hn⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨p, hpr, ho.of_dvd_nat hd, (hpr.pow_dvd_iff_le_factorization hn).mpr he⟩

example (N : ℕ) (ho : Odd N) (hp : N.Perfect)
    (h : ∀ p ∈ N.primeFactors, N.factorization p ≤ 5) : 10 ^ 9118 ≤ N := by
  by_contra! hlt
  obtain ⟨p, hm, he⟩ := oddPerfect_exists_six_le_factorization_of_lt N ho hp hlt
  exact (h p hm).not_gt he

