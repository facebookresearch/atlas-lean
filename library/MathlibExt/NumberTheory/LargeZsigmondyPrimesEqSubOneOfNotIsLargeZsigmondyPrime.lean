/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitiveDivisor
import Mathlib.FieldTheory.Finite.Basic

/-!
# A non-large Zsigmondy prime satisfies `n = q - 1`

Statements from Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62.

A Zsigmondy prime for `(a, b, n)` is a primitive prime divisor of `aⁿ - bⁿ`
(`IntegerSequence.IsPrimitivePrimeDivisor`); it is large if moreover `p² ∣ aⁿ - bⁿ` or
`p > n + 1` (`MetaMathlibExt.IsLargeZsigmondyPrime`). A Zsigmondy prime that is not large
satisfies `n = q - 1` (`MetaMathlibExt.eq_sub_one_of_not_isLargeZsigmondyPrime`): since `a` and
`b` are coprime and `q` divides `aⁿ - bⁿ`, `q` divides neither `a` nor `b`, so Fermat's little
theorem gives `q ∣ a^(q - 1) - b^(q - 1)` and primitivity gives `n ≤ q - 1`, while not being
large forces `q ≤ n + 1`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Large Zsigmondy prime.** Let $a$, $b$, $n$ and $p$ be natural numbers. Then $p$ is a large
Zsigmondy prime for $(a, b, n)$ when $p$ is a primitive prime divisor of the term $a^n - b^n$ of
the integer sequence $(a^m - b^m)_{m \ge 0}$, that is, $n \ge 1$, $p$ is prime, $p$ divides
$a^n - b^n$ and $p$ divides no $a^m - b^m$ with $1 \le m < n$, and moreover $p^2$ divides
$a^n - b^n$ or $p > n + 1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Section 1
(definition after Theorem 1). -/
def IsLargeZsigmondyPrime (a b n p : ℕ) : Prop :=
  IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n p ∧
    ((p : ℤ) ^ 2 ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ∨ n + 1 < p)

/-- **A Zsigmondy prime $q$ that is not large satisfies $n = q - 1$.** Let $a, b$ be coprime
natural numbers and let $n \in \mathbb{N}$. If $q$ is a primitive prime divisor of the term
$a^n - b^n$ of the integer sequence $(a^m - b^m)_{m \ge 0}$ and $q$ is not a large Zsigmondy
prime for $(a, b, n)$, then $n = q - 1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 6.
The source assumes $0 < b < a$ and $n \ge 2$; the general coprime case is derived here. -/
theorem eq_sub_one_of_not_isLargeZsigmondyPrime {a b n q : ℕ}
    (hcop : a.Coprime b)
    (hq : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n q)
    (hql : ¬ IsLargeZsigmondyPrime a b n q) :
    n = q - 1 := by
  have hprime : q.Prime := hq.prime
  have hle : q ≤ n + 1 := not_lt.mp fun h => hql ⟨hq, Or.inr h⟩
  have hqb : ¬ q ∣ b := not_dvd_right_of_prime_dvd_pow_sub_pow hprime hcop hq.dvd hq.one_le
  have hqa : ¬ q ∣ a := not_dvd_left_of_prime_dvd_pow_sub_pow hprime hq.dvd hq.one_le hqb
  have hfermat : ∀ x : ℕ, ¬ q ∣ x → (x : ℤ) ^ (q - 1) ≡ 1 [ZMOD q] := fun x hx =>
    Int.ModEq.pow_card_sub_one_eq_one hprime
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hprime).mpr hx)).isCoprime
  have hdvd : (q : ℤ) ∣ (a : ℤ) ^ (q - 1) - (b : ℤ) ^ (q - 1) :=
    ((hfermat b hqb).trans (hfermat a hqa).symm).dvd
  have hq2 : 2 ≤ q := hprime.two_le
  have hnle : n ≤ q - 1 := hq.toIsPrimitiveDivisor.le_of_dvd (by omega) hdvd
  exact le_antisymm hnle (by omega)

end

end MetaMathlibExt
