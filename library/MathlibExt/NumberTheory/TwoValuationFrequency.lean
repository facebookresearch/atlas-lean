/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Frequencies of two simultaneous prime valuations
-/

namespace Nat
open Finset

private lemma div_error (N d : ℕ) (hd : 0 < d) : |((N / d : ℕ) : ℝ) - N/d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Nat.div_add_mod N d
  have H : (d : ℝ)*(N/d : ℕ)+(N%d : ℕ) = N := by exact_mod_cast h
  have H' : (N%d : ℕ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt N hd
  rw [abs_le]; constructor
  · have hupper : (N : ℝ)/d ≤ (N/d : ℕ)+1 := (div_le_iff₀ hd').mpr (by nlinarith)
    linarith
  · have hlo : ((N/d : ℕ) : ℝ) ≤ N/d :=
      (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self N d)
    linarith

/-- **Joint frequency of two prime valuations.** On the integers from $1$ to $N$, let $C$ count
those having exponents $a,b$ at distinct primes $p,q$. It is the alternating sum of the four
floor quotients with denominators $p^{a+i}q^{b+j}$, $i,j\in\{0,1\}$. Its difference from
$N(1-1/p)(1-1/q)/(p^a q^b)$ has absolute value at most four.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §1.3, Corollary 1.3.9 and Example 1.3.10, pp. 13–14. The four-term formula and explicit constant for arbitrary exponents are derived here. -/
public theorem two_valuation_frequency {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a b N : ℕ) :
    let C := ((range N).filter fun n =>
      (n+1).factorization p = a ∧ (n+1).factorization q = b).card
    let F (i j : ℕ) := ((N / (p ^ i * q ^ j) : ℕ) : ℝ)
    (C : ℝ) = F a b - F (a+1) b - F a (b+1) + F (a+1) (b+1) ∧
      |(C : ℝ) - N * (1 - 1/(p : ℝ)) * (1 - 1/(q : ℝ)) / ((p : ℝ)^a * (q : ℝ)^b)| ≤ 4 := by
  classical
  intro C F
  let I (i j n : ℕ) : ℝ := if i ≤ (n+1).factorization p ∧ j ≤ (n+1).factorization q then 1 else 0
  have count (i j : ℕ) : ∑ n ∈ range N, I i j n = F i j := by
    have H (n : ℕ) : (i ≤ (n+1).factorization p ∧ j ≤ (n+1).factorization q) ↔ p^i*q^j ∣ n+1 := by
      rw [← hp.pow_dvd_iff_le_factorization (by omega),
        ← hq.pow_dvd_iff_le_factorization (by omega)]
      exact ⟨fun h => (Nat.coprime_pow_primes i j hp hq hne).mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩
    simp only [I, H, F, ← Nat.card_multiples, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have eqn : (C : ℝ) = F a b - F (a+1) b - F a (b+1) + F (a+1) (b+1) := by
    simp only [C, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← count, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro n _; simp only [I]; split_ifs <;> first | omega | norm_num
  refine ⟨eqn,?_⟩
  let A (i j : ℕ) := (N : ℝ) / ((p : ℝ)^i*(q : ℝ)^j)
  have err (i j : ℕ) : |F i j - A i j| ≤ 1 := by
    have hpos := Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)
    simpa only [A,F,Nat.cast_mul,Nat.cast_pow] using div_error N (p^i*q^j) hpos
  have main : (N : ℝ)*(1-1/(p : ℝ))*(1-1/(q : ℝ))/((p : ℝ)^a*(q : ℝ)^b) =
      A a b - A (a+1) b - A a (b+1) + A (a+1) (b+1) := by
    dsimp [A]; simp only [pow_succ]; field_simp; ring
  rw [eqn,main,abs_le]
  have e₁ := abs_le.mp (err a b); have e₂ := abs_le.mp (err (a+1) b)
  have e₃ := abs_le.mp (err a (b+1)); have e₄ := abs_le.mp (err (a+1) (b+1))
  constructor <;> linarith

end Nat
