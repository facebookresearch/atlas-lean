/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Data.Nat.Prime.Basic

/-!
# Odd prime divisors of numbers one less than a square
-/

namespace Nat

/-- Every integer $n \ge 1000$ for which $n+1$ is the square of a positive integer has an
odd prime factor.

Source: [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite polynomials*
(arXiv:2007.00065v1, §6, proof of Lemma 34, power-of-two case, p. 20)][grosu2021wronskian]
(not read; unverified). -/
theorem_wanted exists_odd_prime_and_dvd_of_add_one_eq_sq {n : ℕ} (hn : 1000 ≤ n)
    (hs : ∃ s : ℕ, 0 < s ∧ n + 1 = s ^ 2) : ∃ p, Nat.Prime p ∧ p ∣ n ∧ Odd p

end Nat
