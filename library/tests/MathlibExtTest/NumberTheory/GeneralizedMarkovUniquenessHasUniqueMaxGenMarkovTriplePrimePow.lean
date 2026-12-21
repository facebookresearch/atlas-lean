/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrimePow
import Mathlib.Tactic.NormNum

/-!
# Tests of uniqueness for prime-power generalized Markov numbers

Concrete instances for each of the three conditions on $k$ (the case $k = 2$, an even
$k \ge 4$ and an odd $k$), and equality of endpoint sums in the doubled-prime-power case.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.7.
-/

namespace MathlibExtTest.NumberTheory
namespace GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrimePow

open MetaMathlibExt

/-- The case `k = 2`: `25 = 5 ^ 2` is the square of the Markov number `5`. -/
example : HasUniqueMaxGenMarkovTriple 2 25 := by
  apply hasUniqueMaxGenMarkovTriple_prime_pow (p := 5) (m := 2)
  · exact ⟨1, 4, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · omega
  · left; norm_num
  · left; rfl

/-- The case `k = 2` with a prime power of the prime `13`. -/
example : HasUniqueMaxGenMarkovTriple 2 169 := by
  apply hasUniqueMaxGenMarkovTriple_prime_pow (p := 13) (m := 2)
  · exact ⟨1, 25, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · omega
  · left; norm_num
  · left; rfl

/-- An even parameter `k = 6 ≥ 4`, with `41 ^ 2` dividing neither `4` nor `2`. -/
example : HasUniqueMaxGenMarkovTriple 6 1681 := by
  apply hasUniqueMaxGenMarkovTriple_prime_pow (p := 41) (m := 2)
  · exact ⟨1, 113, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · omega
  · left; norm_num
  · right; left; refine ⟨by omega, by decide, by norm_num, by norm_num⟩

/-- An odd parameter `k = 3`, with `19 ^ 2` dividing neither `5` nor `1`. -/
example : HasUniqueMaxGenMarkovTriple 3 361 := by
  apply hasUniqueMaxGenMarkovTriple_prime_pow (p := 19) (m := 2)
  · exact ⟨1, 41, by norm_num [IsGenMarkovTriple]⟩
  · decide
  · omega
  · left; norm_num
  · right; right; refine ⟨by decide, by norm_num, by norm_num⟩

/-- For `k = 2`, two maximal triples with the same doubled prime-power maximum have the same
endpoint sum. -/
example {p m a c a' c' : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    (h : IsGenMarkovTriple 2 a (2 * p ^ m) c)
    (h' : IsGenMarkovTriple 2 a' (2 * p ^ m) c')
    (ha : a ≤ 2 * p ^ m) (hc : c ≤ 2 * p ^ m)
    (ha' : a' ≤ 2 * p ^ m) (hc' : c' ≤ 2 * p ^ m) : a + c = a' + c' := by
  obtain ⟨u, v, _, _, _, huniq⟩ := hasUniqueMaxGenMarkovTriple_prime_pow
    ⟨a, c, h⟩ hp hm (Or.inr rfl) (Or.inl rfl)
  rcases huniq a c h ha hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases huniq a' c' h' ha' hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrimePow
end MathlibExtTest.NumberTheory
