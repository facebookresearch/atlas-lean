/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith

/-!
# Large prime factors of middle binomial coefficients

## References

* C. Pomerance, [*Divisors of the Middle Binomial Coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
  §§1–2, pp. 636–637.
-/

namespace MetaMathlibExt

/-- **Exact exponent in the large-prime range.** If $p$ is prime and $2n<p^2$, the exponent
of $p$ in the middle binomial coefficient $\binom{2n}{n}$ is one when $2(n\bmod p)\ge p$,
and zero otherwise.

Source: C. Pomerance, [*Divisors of the Middle Binomial Coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
§3, p. 637, Kummer’s carry criterion; the one-place formula is derived here. -/
public theorem central_binom_large_prime_exponent {p n : ℕ} (hp : p.Prime) (h : 2 * n < p ^ 2) :
    n.centralBinom.factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hp.ne_zero]
  have hl := Nat.log_lt_of_lt_pow (by omega : n + n ≠ 0) (show n + n < p ^ 2 by omega)
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hl,
    show Finset.Ico 1 2 = {1} from Nat.Ico_succ_singleton 1]
  simp [two_mul, Finset.filter_singleton]; split <;> simp

/-- **Each prime between $n$ and $2n$ occurs exactly once.** If $n<p\le2n$ with $p$ prime,
the exponent of $p$ in $\binom{2n}{n}$ equals one.

Source: C. Pomerance, [*Divisors of the Middle Binomial Coefficient*](https://math.dartmouth.edu/~carlp/amm2015.pdf),
§1, p. 636, product of primes in the interval; exact multiplicity follows from §3, p. 637. -/
public theorem central_binom_prime_band_one {p n : ℕ} (hp : p.Prime) (h₁ : n < p)
    (h₂ : p ≤ 2 * n) : n.centralBinom.factorization p = 1 := by
  rw [central_binom_large_prime_exponent hp (by nlinarith [hp.two_le]),Nat.mod_eq_of_lt h₁,
    ite_eq_left h₂]

end MetaMathlibExt
