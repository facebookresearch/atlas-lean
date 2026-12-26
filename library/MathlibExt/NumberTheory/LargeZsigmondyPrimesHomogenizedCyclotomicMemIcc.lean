/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bounds for homogenized cyclotomic values

For integers `a > b > 0` and `n ≥ 1`, the homogenized cyclotomic value `Φₙ(a, b)` lies
between `(a - b)^φ(n)` and `(a + b)^φ(n)`.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (ii)
(quoted from reference [6]).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Bounds for homogenized cyclotomic values.** Let $a > b$ be positive integers and let
$n \ge 1$. Then the homogenized cyclotomic value $\Phi_n(a, b)$ satisfies
$(a - b)^{\varphi(n)} \le \Phi_n(a, b) \le (a + b)^{\varphi(n)}$, where $\varphi$ is Euler's
totient function.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (ii)
(quoted from reference [6]). -/
public theorem homogenizedCyclotomic_mem_Icc {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hn : 0 < n) :
    ((a : ℤ) - b) ^ Nat.totient n ≤ homogenizedCyclotomic n a b ∧
      homogenizedCyclotomic n a b ≤ ((a : ℤ) + b) ^ Nat.totient n
    := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hba' : (b : ℝ) < a := by exact_mod_cast hba
  have hq : (1 : ℝ) < a / b := (one_lt_div hb').2 hba'
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ Nat.totient (n + 1) := pow_nonneg hb'.le _
  have hlo := mul_le_mul_of_nonneg_left
    (Polynomial.sub_one_pow_totient_le_cyclotomic_eval hq (n + 1)) hpow
  have hhi := mul_le_mul_of_nonneg_left
    (Polynomial.cyclotomic_eval_le_add_one_pow_totient hq (n + 1)) hpow
  have hsub : (b : ℝ) * (a / b - 1) = a - b := by
    rw [mul_sub, mul_div_cancel₀ _ hb'.ne', mul_one]
  have hadd : (b : ℝ) * (a / b + 1) = a + b := by
    rw [mul_add, mul_div_cancel₀ _ hb'.ne', mul_one]
  have hcast := homogenizedCyclotomic_cast (K := ℝ) (n + 1) (a : ℤ) (b : ℤ)
    (by exact_mod_cast hb'.ne')
  push_cast at hcast
  rw [← hcast, ← mul_pow, hsub] at hlo
  rw [← hcast, ← mul_pow, hadd] at hhi
  exact_mod_cast And.intro hlo hhi

private theorem homogenizedCyclotomic_zero_right_aux (n : ℕ) (a : ℤ) :
    homogenizedCyclotomic n a 0 = a ^ Nat.totient n := by
  have hc : (Polynomial.cyclotomic n ℤ).coeff (Nat.totient n) = 1 := by
    rw [← Polynomial.natDegree_cyclotomic n ℤ]
    exact (Polynomial.cyclotomic.monic n ℤ).coeff_natDegree
  rw [homogenizedCyclotomic, Finset.sum_eq_single (Nat.totient n)]
  · simp [hc]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    have hpos : 0 < Nat.totient n - i := by omega
    simp [zero_pow hpos.ne']
  · simp

private theorem cyclotomic_eval_one_bounds (n : ℕ) :
    (1 - 1 : ℝ) ^ Nat.totient n ≤ (Polynomial.cyclotomic n ℝ).eval 1 ∧
      (Polynomial.cyclotomic n ℝ).eval 1 ≤ (1 + 1 : ℝ) ^ Nat.totient n := by
  let S : Set ℝ := {x | (x - 1) ^ Nat.totient n ≤ (Polynomial.cyclotomic n ℝ).eval x ∧
      (Polynomial.cyclotomic n ℝ).eval x ≤ (x + 1) ^ Nat.totient n}
  have hc : Continuous (Polynomial.cyclotomic n ℝ).eval := Polynomial.continuous _
  have hlo : Continuous (fun x : ℝ => (x - 1) ^ Nat.totient n) :=
    (continuous_id.sub continuous_const).pow _
  have hhi : Continuous (fun x : ℝ => (x + 1) ^ Nat.totient n) :=
    (continuous_id.add continuous_const).pow _
  have hs : IsClosed S := (isClosed_le hlo hc).inter (isClosed_le hc hhi)
  have hsub : Set.Ioi (1 : ℝ) ⊆ S := fun _ hx =>
    ⟨Polynomial.sub_one_pow_totient_le_cyclotomic_eval hx n,
      Polynomial.cyclotomic_eval_le_add_one_pow_totient hx n⟩
  exact hs.closure_subset_iff.mpr hsub (by rw [closure_Ioi]; exact le_rfl)

/-- **Homogenized cyclotomic bounds for weakly ordered natural numbers.** Let $n,a,b$ be
nonnegative integers with $b \le a$. For $n \ge 1$, let $\varphi(n)$ be Euler's totient,
the number of integers from $1$ to $n$ coprime to $n$, and let $\Phi_n(X)$ be the $n$th
cyclotomic polynomial over $\mathbb{Z}$. Set $\varphi(0)=0$ and $\Phi_0(X)=1$.

Write $d=\varphi(n)$ and $\Phi_n(X)=\sum_{i=0}^d c_i X^i$. Its degree-$d$ homogenization is

$$
\Phi_n(a,b)=\sum_{i=0}^d c_i a^i b^{d-i}.
$$

All arithmetic on the values and bases of powers, including $a-b$ and $a+b$, is in
$\mathbb{Z}$. Exponents are nonnegative integers, with $x^0=1$ also when $x=0$, so the
coefficient formula applies at $b=0$ as well.

Then

$$
(a-b)^{\varphi(n)} \le \Phi_n(a,b)
\quad\text{and}\quad
\Phi_n(a,b) \le (a+b)^{\varphi(n)}.
$$

Source: Ömer Avcı, [*Large Zsigmondy Primes*](https://math.colgate.edu/~integers/y62/y62.pdf),
INTEGERS 24 (2024), Article A62, Lemma 3(ii), p. 3, for $0<b<a$ and $n\ge 1$.
The extension to $n=0$, $b=0$, or $a=b$ is proved here. -/
public theorem homogenizedCyclotomic_mem_Icc_of_le {a b n : ℕ} (hba : b ≤ a) :
    ((a : ℤ) - b) ^ Nat.totient n ≤ homogenizedCyclotomic n a b ∧
      homogenizedCyclotomic n a b ≤ ((a : ℤ) + b) ^ Nat.totient n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [homogenizedCyclotomic, Polynomial.cyclotomic_zero]
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · simp [homogenizedCyclotomic_zero_right_aux]
  rcases lt_or_eq_of_le hba with hlt | heq
  · exact homogenizedCyclotomic_mem_Icc hb hlt hn
  subst a
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hcast := homogenizedCyclotomic_cast (K := ℝ) n (b : ℤ) (b : ℤ)
    (by exact_mod_cast hb'.ne')
  push_cast at hcast
  rw [div_self hb'.ne'] at hcast
  have hpow : (0 : ℝ) ≤ (b : ℝ) ^ Nat.totient n := pow_nonneg hb'.le _
  have hlo := mul_le_mul_of_nonneg_left (cyclotomic_eval_one_bounds n).1 hpow
  have hhi := mul_le_mul_of_nonneg_left (cyclotomic_eval_one_bounds n).2 hpow
  rw [← hcast, ← mul_pow, sub_self, mul_zero] at hlo
  rw [← hcast, ← mul_pow, mul_add, mul_one] at hhi
  rw [sub_self]
  exact_mod_cast And.intro hlo hhi

end

end MetaMathlibExt
