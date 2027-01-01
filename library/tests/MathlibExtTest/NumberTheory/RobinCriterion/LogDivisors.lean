/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.LogDivisors

/-! # A finite set with an extra prime -/

namespace MetaMathlibExt.Robin

example : logSigma 1 = 0 := by
  rw [logSigma_eq (s := {2}) one_ne_zero (by simp)]
  simp [primeGain]

example (p : ℕ) (hp : p.Prime) (n : ℕ) : logSigma (p ^ n) = primeGain p n := by
  have hs : (p ^ n).primeFactors ⊆ {p} := by
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq h.1 hp).mp (h.1.dvd_of_dvd_pow h.2.1))
  rw [logSigma_eq (pow_ne_zero n hp.ne_zero) hs, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

end MetaMathlibExt.Robin
