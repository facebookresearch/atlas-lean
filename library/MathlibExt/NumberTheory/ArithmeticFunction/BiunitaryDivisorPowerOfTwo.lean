/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryDivisor
import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect

/-!
# A power of two dividing the biunitary divisor sum

For a positive even natural number, the biunitary divisor sum is divisible by two to the power
of one less than the number of distinct prime factors. Removing the full power of two reduces
this to the odd-input bound via coprime multiplicativity.

## References

* Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
  Journal of Integer Sequences 28 (2025), Article 25.4.5, pp. 1–15, Lemma 2 (p. 3).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Yamada/yamada13.pdf
* Tomohiro Yamada, *2 and 9 are the only biunitary superperfect numbers*, Annales Universitatis
  Scientiarum Budapestinensis de Rolando Eötvös Nominatae, Sectio Computatorica 48 (2018),
  247–256, Lemma 2.1 (p. 251), the earlier result cited by Yamada (2025).
  https://ac.inf.elte.hu/Vol_048_2018/doi/247_48.pdf
* Charles R. Wall, *Bi-unitary perfect numbers*, Proceedings of the American Mathematical
  Society 33 (1972), 39–42, for coprime multiplicativity, recalled in Yamada's Section 2.
* The proof uses `sigmaBiunitary_mul_of_coprime` and
  `two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd` from `BiunitaryTriperfect`.
-/

namespace MetaMathlibExt

/-- **Divisibility of the biunitary divisor sum of an even number by a power of two.** For every
positive even natural number $n$, writing $\omega(n)$ for the number of distinct prime factors of
$n$, the power $2^{\omega(n) - 1}$ divides the biunitary divisor sum $\sigma^{**}(n)$.

Source: Tomohiro Yamada, *Determining all Biunitary Triperfect Numbers of a Certain Form*,
Journal of Integer Sequences 28 (2025), Article 25.4.5, Lemma 2 (`jis-2025-25.4.5-lem-2`). -/
public theorem two_pow_card_primeFactors_sub_one_dvd_sigmaBiunitary_of_even (n : ℕ)
    (hn : 0 < n) (he : Even n) : 2 ^ (n.primeFactors.card - 1) ∣ sigmaBiunitary n := by
  have htwo := Nat.prime_two.mem_primeFactors (even_iff_two_dvd.mp he) hn.ne'
  have hcard : (ordCompl[2] n).primeFactors.card = n.primeFactors.card - 1 := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
      Nat.support_factorization, Finset.card_erase_of_mem htwo]
  have hodd : Odd (ordCompl[2] n) := Nat.not_even_iff_odd.mp
    (mt even_iff_two_dvd.mp (Nat.not_dvd_ordCompl Nat.prime_two hn.ne'))
  have hcop : (2 ^ n.factorization 2).Coprime (ordCompl[2] n) :=
    (Nat.coprime_ordCompl Nat.prime_two hn.ne').pow_left _
  rw [← hcard]
  calc
    _ ∣ sigmaBiunitary (ordCompl[2] n) :=
      two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd _ hodd
    _ ∣ sigmaBiunitary (2 ^ n.factorization 2) * sigmaBiunitary (ordCompl[2] n) :=
      dvd_mul_left _ _
    _ = sigmaBiunitary n := by
      rw [← sigmaBiunitary_mul_of_coprime hcop, Nat.ordProj_mul_ordCompl_eq_self]

end MetaMathlibExt
