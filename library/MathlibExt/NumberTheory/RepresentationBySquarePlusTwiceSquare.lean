/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.QuadraticForms.SqrtNeg2Count

/-!
# The integers represented by a square plus twice a square

## References

* S. Charlton, [*Primes of the form $x^2+ny^2$*](https://www.math.uni-hamburg.de/en/personen/charlton/teaching/primes_17/primes.pdf),
  summer 2017, §2, Exercise 2.9, pp. 16–17.
-/

namespace MetaMathlibExt

open SumSquares

private def good (n : ℕ) := ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (n.factorization p)

private lemma good_pow (p e : ℕ) (hp : p.Prime) :
    good (p ^ e) ↔ (p % 8 = 5 ∨ p % 8 = 7 → Even e) := by
  simp only [good, Nat.factorization_pow, hp.factorization, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h hi; simpa using h p hp hi
  · intro h q _ hq
    by_cases he : p = q
    · subst q; simpa using h hq
    · simp [Finsupp.single_eq_of_ne (Ne.symm he)]

private lemma good_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    good (a*b) ↔ good a ∧ good b := by
  have disj p (hp : p.Prime) : ¬ p ∣ a ∨ ¬ p ∣ b := by
    by_contra! hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd.1,hd.2⟩) h
  simp only [good, Nat.factorization_mul ha hb, Finsupp.add_apply]
  constructor
  · intro he
    constructor <;> intro p hp hr <;> have hh := he p hp hr <;>
      rcases disj p hp with hd | hd
    all_goals first | simp [Nat.factorization_eq_zero_of_not_dvd hd] |
      simpa [Nat.factorization_eq_zero_of_not_dvd hd] using hh
  · rintro ⟨h₁,h₂⟩ p hp hr; exact (h₁ p hp hr).add (h₂ p hp hr)

private lemma character_nonzero (n : ℕ) (hn : 0 < n) : divChiNeg2Sum n ≠ 0 ↔ good n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [divChiNeg2Sum_one, good]
  | prime_pow p e hp _ =>
    rw [good_pow _ _ hp]
    rcases hp.eq_two_or_odd with rfl | ho
    · simp [divChiNeg2Sum_prime_pow_two]
    · by_cases hi : p % 8 = 5 ∨ p % 8 = 7
      · rw [divChiNeg2Sum_prime_pow_inert hp hi]; by_cases he : Even e <;> simp [he,hi]
      · have hs : p % 8 = 1 ∨ p % 8 = 3 := by omega
        simp [divChiNeg2Sum_prime_pow_split hp hs, hi]; omega
  | coprime a b ha hb h iha ihb =>
    rw [good_mul (by omega) (by omega) h, divChiNeg2Sum_mul_of_coprime h, mul_ne_zero_iff,
      iha (by omega), ihb (by omega)]

/-- **Integers represented by a square plus twice a square.** A positive integer $n$ is
$x^2+2y^2$ for integers $x,y$ if and only if every prime congruent to $5$ or $7$ modulo $8$
has even exponent in $n$.

Source: S. Charlton, [*Primes of the form $x^2+ny^2$*](https://www.math.uni-hamburg.de/en/personen/charlton/teaching/primes_17/primes.pdf),
Ex. 2.9, pp. 16–17; the composite criterion requested in part (iv) is derived here. -/
public theorem sq_add_two_mul_sq_rep_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (n : ℤ)) ↔
      ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (n.factorization p) := by
  let T := {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = (n : ℤ)}
  have hT : Nonempty T ↔ ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (n : ℤ) :=
    ⟨fun ⟨p⟩ ↦ ⟨p.val.1,p.val.2,p.property⟩,fun ⟨x,y,h⟩ ↦ ⟨⟨(x,y),h⟩⟩⟩
  change _ ↔ good n
  rw [← hT, ← Fintype.card_pos_iff, ← character_nonzero n hn]
  have h := x2_add_two_sq_count n hn
  change (Fintype.card T : ℤ) = 2 * divChiNeg2Sum n at h
  omega

end MetaMathlibExt
