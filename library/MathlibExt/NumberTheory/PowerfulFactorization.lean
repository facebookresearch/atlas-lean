/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import MathlibExt.NumberTheory.KFull

/-!
# Square–cube factorization of powerful numbers

`PowerfulFactorization.bijection` parametrizes all powerful numbers, including the even ones.
-/

namespace PowerfulFactorization

private theorem exists_factorization {n : ℕ} (hn : Nat.IsKFull 2 n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ a ^ 2 * b ^ 3 = n := by
  obtain ⟨b, c, hb, hc, rfl, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn.1)
  -- Every prime in the squarefree part must occur again in the square part.
  have hbc : b ∣ c := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff hc.ne']
    intro p hp
    obtain ⟨hprime, hpb, _⟩ := Nat.mem_primeFactors.mp hp
    have hsq := hn.2 p hprime (dvd_mul_of_dvd_right hpb _)
    rw [sq] at hsq
    exact Nat.mem_primeFactors.mpr ⟨hprime,
      hprime.dvd_of_dvd_pow (hsf.dvd_of_squarefree_of_mul_dvd_mul_left hsq), hc.ne'⟩
  obtain ⟨a, rfl⟩ := hbc
  refine ⟨a, b, Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hc, hb, hsf, ?_⟩
  rw [mul_pow, mul_comm (b ^ 2), mul_assoc, pow_succ b 2]

private theorem factorization_sq_mul_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne'),
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **Unique square–cube factorization of powerful numbers.** The map $(a,b) \mapsto a^2 b^3$
is a bijection from pairs of positive integers with $b$ squarefree onto the positive integers
$n$ for which $p^2$ divides $n$ whenever a prime $p$ divides $n$. The factors $a$ and $b$
need not be coprime. The pair $(1,1)$ maps to $1$.

Source: Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical
Theory* (Cambridge University Press, online 2010), §2.4, p. 67, observation in the proof of
Theorem 2.16 (not read; unverified) -/
public theorem bijection :
    Set.BijOn (fun x : ℕ × ℕ => x.1 ^ 2 * x.2 ^ 3)
      {x | 0 < x.1 ∧ 0 < x.2 ∧ Squarefree x.2} {n | Nat.IsKFull 2 n} ∧
    (1, 1) ∈ {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧ Squarefree x.2} ∧
    (1 : ℕ) ^ 2 * 1 ^ 3 = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, by simp, rfl⟩
  · rintro x ⟨ha, hb, _⟩
    have hne : x.1 ^ 2 * x.2 ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero _ ha.ne') (pow_ne_zero _ hb.ne')
    apply (Nat.isKFull_iff_factorization hne).mpr
    intro p hp hd
    have hpos := hp.factorization_pos_of_dvd hne hd
    rw [factorization_sq_mul_cube ha hb] at hpos ⊢
    omega
  · rintro x ⟨ha, hb, hsb⟩ y ⟨hc, hd, hsd⟩ hxy
    -- Parity determines the exponent in the squarefree factor, then the other exponent.
    have h (p : ℕ) : x.1.factorization p = y.1.factorization p ∧
        x.2.factorization p = y.2.factorization p := by
      have he := congrArg (fun n : ℕ => n.factorization p) hxy
      dsimp only at he
      rw [factorization_sq_mul_cube ha hb, factorization_sq_mul_cube hc hd] at he
      have hbp := hsb.natFactorization_le_one p
      have hdp := hsd.natFactorization_le_one p
      omega
    exact Prod.ext (Nat.eq_of_factorization_eq ha.ne' hc.ne' fun p => (h p).1)
      (Nat.eq_of_factorization_eq hb.ne' hd.ne' fun p => (h p).2)
  · intro n hn
    obtain ⟨a, b, ha, hb, hsf, h⟩ := exists_factorization hn
    exact ⟨(a, b), ⟨ha, hb, hsf⟩, h⟩

end PowerfulFactorization
