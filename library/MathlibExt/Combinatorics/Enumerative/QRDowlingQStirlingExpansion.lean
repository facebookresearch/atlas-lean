/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.QRWhitneyNumbers
public import MathlibExt.NumberTheory.QRDowlingPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/-- Vanishing above the diagonal from a two-term recurrence. -/
private theorem vanish_of_rec_aux
    (f : ℕ → ℕ → ℂ)
    (h0 : ∀ k : ℕ, f 0 (k + 1) = 0)
    (hs : ∀ a k : ℕ, ∃ A : ℂ, ∃ B : ℂ,
      f (a + 1) (k + 1) = A * f a k + B * f a (k + 1)) :
    ∀ a b : ℕ, a < b → f a b = 0 := by
  intro a
  induction a with
  | zero =>
      intro b hb
      cases b with
      | zero => omega
      | succ c => exact h0 c
  | succ a ih =>
      intro b hb
      cases b with
      | zero => omega
      | succ c =>
          obtain ⟨A, B, hAB⟩ := hs a c
          rw [hAB, ih c (by omega), ih (c + 1) (by omega), mul_zero, mul_zero,
            add_zero]

/-- Factoring one `m` out of a truncated-subtraction power, using vanishing. -/
private theorem mpow_sub_factor_aux
    (m : ℂ) (j k : ℕ) (c : ℂ)
    (hc : j < k + 1 → c = 0) :
    m ^ (j - k) * c = m * (m ^ (j - (k + 1)) * c) := by
  by_cases h : j < k + 1
  · simp [hc h]
  · have he : j - k = (j - (k + 1)) + 1 := by omega
    rw [he, pow_succ]
    ring

/-- **(q, r)-Whitney numbers of the second kind through q-Stirling numbers.** Let
$m, r, q \in \mathbb{C}$ and write $[k + 1]_q = 1 + q + \dots + q^k$. Let $S$ be a complex-valued
function on pairs of natural numbers satisfying the recurrence of the $q$-Stirling numbers of the
second kind: for all $a, k \in \mathbb{N}$, $S(0, 0) = 1$, $S(0, k + 1) = 0$, $S(a + 1, 0) = 0$
and $S(a + 1, k + 1) = q^k S(a, k) + [k + 1]_q \, S(a, k + 1)$. Then for all $a, k \in \mathbb{N}$
the $(q, r)$-Whitney numbers of the second kind satisfy
$$W_{m,r,q}(a, k) = \sum_{j=0}^{a} \binom{a}{j} r^{a-j} m^{j-k} S(j, k),$$
where the exponent $j - k$ is read as $0$ when $j < k$. -/
theorem QRWhitney.whitneySecond_eq_sum_qStirlingSecond
    (m r q : ℂ)
    (qStirlingSecond : ℕ → ℕ → ℂ)
    (hq_zero_zero : qStirlingSecond 0 0 = 1)
    (hq_zero_succ : ∀ k : ℕ, qStirlingSecond 0 (k + 1) = 0)
    (hq_succ_zero : ∀ a : ℕ, qStirlingSecond (a + 1) 0 = 0)
    (hq_succ_succ : ∀ a k : ℕ,
      qStirlingSecond (a + 1) (k + 1) =
        q ^ k * qStirlingSecond a k + QRWhitney.qBrack q (k + 1) * qStirlingSecond a (k + 1)) :
    ∀ a k : ℕ, QRWhitney.whitneySecond m r q a k =
      ∑ j ∈ Finset.range (a + 1),
        (Nat.choose a j : ℂ) * r ^ (a - j) * m ^ (j - k) *
          qStirlingSecond j k := by
  have Svan : ∀ a b : ℕ, a < b → qStirlingSecond a b = 0 :=
    vanish_of_rec_aux qStirlingSecond hq_zero_succ (fun a k =>
      ⟨q ^ k, QRWhitney.qBrack q (k + 1), hq_succ_succ a k⟩)
  intro a
  induction a with
  | zero =>
      intro k
      cases k with
      | zero => simp [QRWhitney.whitneySecond_zero_zero, hq_zero_zero]
      | succ k => simp [QRWhitney.whitneySecond_zero_succ, hq_zero_succ]
  | succ a ih =>
      intro k
      cases k with
      | zero =>
          rw [QRWhitney.whitneySecond_succ_zero, ih 0, Finset.sum_range_succ',
            Finset.sum_range_succ']
          simp [hq_succ_zero, hq_zero_zero, pow_succ']
      | succ k =>
          have pascal := Finset.sum_choose_succ_mul (fun j e =>
            r ^ e * m ^ (j - (k + 1)) * qStirlingSecond j (k + 1)) a
          simp only [← mul_assoc] at pascal
          rw [pascal, QRWhitney.whitneySecond_succ_succ, ih k, ih (k + 1), Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hA := mpow_sub_factor_aux m j k _ (Svan j (k + 1))
          rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hj), Nat.add_sub_add_right,
            hq_succ_succ, mul_assoc _ (m ^ (j - k)) (_ + _), mul_add,
            mul_left_comm _ (QRWhitney.qBrack q _), hA]
          ring

/--
**Expansion of the (q, r)-Dowling polynomial in q-Stirling numbers.** Let
$m, r, q, x \in \mathbb{C}$ and $n \in \mathbb{N}$, and write $[k + 1]_q = 1 + q + \dots + q^k$.
Let $S$ be a complex-valued function on pairs of natural numbers satisfying the recurrence of the
$q$-Stirling numbers of the second kind: for all $a, k \in \mathbb{N}$, $S(0, 0) = 1$,
$S(0, k + 1) = 0$, $S(a + 1, 0) = 0$ and $S(a + 1, k + 1) = q^k S(a, k) + [k + 1]_q \, S(a, k + 1)$.
Let $W_{m,r,q}$ be the $(q, r)$-Whitney numbers of the second kind, and let $D_n(x)$ be the
value at $x$ of the $(q, r)$-Dowling polynomial $\sum_{k=0}^{n} W_{m,r,q}(n, k) \, X^k$. Then
$$D_n(x) = \sum_{k=0}^{n} \binom{n}{k} r^{n-k} \sum_{j=0}^{k} m^{k-j} S(k, j) \, x^j.$$

Source: M. M. Mangontarum, *Some Theorems and Applications of the (q,r)-Whitney
Numbers*, Journal of Integer Sequences 20 (2017), Article 17.2.5, theorem equation
`genpriv`, lines 782-789,
<https://cs.uwaterloo.ca/journals/JIS/VOL20/Mangontarum/mango4.tex>.
-/
theorem eval_qrDowlingPolynomial_whitneySecond
    (m r q x : ℂ) (n : ℕ)
    (qStirlingSecond : ℕ → ℕ → ℂ)
    (hq_zero_zero : qStirlingSecond 0 0 = 1)
    (hq_zero_succ : ∀ k : ℕ, qStirlingSecond 0 (k + 1) = 0)
    (hq_succ_zero : ∀ a : ℕ, qStirlingSecond (a + 1) 0 = 0)
    (hq_succ_succ : ∀ a k : ℕ,
      qStirlingSecond (a + 1) (k + 1) =
        q ^ k * qStirlingSecond a k + QRWhitney.qBrack q (k + 1) * qStirlingSecond a (k + 1)) :
    Polynomial.eval x (qrDowlingPolynomial (QRWhitney.whitneySecond m r q) n) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * r ^ (n - k) *
          ∑ j ∈ Finset.range (k + 1),
            m ^ (k - j) * qStirlingSecond k j * x ^ j := by
  have Svan : ∀ a b : ℕ, a < b → qStirlingSecond a b = 0 :=
    vanish_of_rec_aux qStirlingSecond hq_zero_succ (fun a k =>
      ⟨q ^ k, QRWhitney.qBrack q (k + 1), hq_succ_succ a k⟩)
  have Wkey := QRWhitney.whitneySecond_eq_sum_qStirlingSecond m r q qStirlingSecond
    hq_zero_zero hq_zero_succ hq_succ_zero hq_succ_succ
  rw [qrDowlingPolynomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Wkey, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.eventually_constant_sum (N := k + 1)
    (fun t ht => by simp [Svan k t ht]) (Finset.mem_range.mp hk)]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- A family with the `(q, r)`-Whitney recurrence of the second kind is
`QRWhitney.whitneySecond`. -/
private theorem whitneySecond_eq_of_rec
    (q m r : ℂ)
    (W : ℕ → ℕ → ℂ)
    (hW_zero_zero : W 0 0 = 1)
    (hW_zero_succ : ∀ k : ℕ, W 0 (k + 1) = 0)
    (hW_succ_zero : ∀ a : ℕ, W (a + 1) 0 = r ^ (a + 1))
    (hW_succ_succ : ∀ a k : ℕ,
      W (a + 1) (k + 1) =
        q ^ k * W a k + (m * (∑ i ∈ Finset.range (k + 1), q ^ i) + r) * W a (k + 1)) :
    ∀ a k : ℕ, W a k = QRWhitney.whitneySecond m r q a k := by
  intro a
  induction a with
  | zero =>
      intro k
      cases k with
      | zero => rw [hW_zero_zero, QRWhitney.whitneySecond_zero_zero]
      | succ k => rw [hW_zero_succ, QRWhitney.whitneySecond_zero_succ]
  | succ a ih =>
      intro k
      cases k with
      | zero =>
          have h0 : W a 0 = r ^ a := by
            cases a with
            | zero => rw [hW_zero_zero, pow_zero]
            | succ a => exact hW_succ_zero a
          rw [hW_succ_zero, QRWhitney.whitneySecond_succ_zero, ← ih 0, h0, pow_succ']
      | succ k =>
          rw [hW_succ_succ, QRWhitney.whitneySecond_succ_succ, ih k, ih (k + 1)]
          rfl

/--
**(q, r)-Dowling polynomial expansion from the defining recurrences.** Let
$q, m, r, x \in \mathbb{C}$ and $n \in \mathbb{N}$, and write $[k + 1]_q = \sum_{i=0}^{k} q^i$.
Let $S$ and $W$ be complex-valued functions on pairs of natural numbers, and let $D(a, y)$ be a
complex-valued function of $a \in \mathbb{N}$ and $y \in \mathbb{C}$, such that for all
$a, k \in \mathbb{N}$ and $y \in \mathbb{C}$: $S(0, 0) = 1$, $S(0, k + 1) = 0$, $S(a + 1, 0) = 0$
and $S(a + 1, k + 1) = q^k S(a, k) + [k + 1]_q \, S(a, k + 1)$ (the recurrence of the
$q$-Stirling numbers of the second kind); $W(0, 0) = 1$, $W(0, k + 1) = 0$,
$W(a + 1, 0) = r^{a + 1}$ and $W(a + 1, k + 1) = q^k W(a, k) + (m [k + 1]_q + r) \, W(a, k + 1)$
(the recurrence of the $(q, r)$-Whitney numbers of the second kind); and
$D(a, y) = \sum_{k=0}^{a} W(a, k) \, y^k$ (the $(q, r)$-Dowling polynomial). Then
$$D(n, x) = \sum_{k=0}^{n} \binom{n}{k} r^{n-k} \sum_{j=0}^{k} m^{k-j} S(k, j) \, x^j.$$

Proves `Wanted` entry `q_r_dowling_polynomial_q_stirling_expansion`.

Source: M. M. Mangontarum, *Some Theorems and Applications of the (q,r)-Whitney
Numbers*, Journal of Integer Sequences 20 (2017), Article 17.2.5, theorem equation
`genpriv`, lines 782-789,
<https://cs.uwaterloo.ca/journals/JIS/VOL20/Mangontarum/mango4.tex>.
-/
theorem q_r_dowling_polynomial_q_stirling_expansion
    (q m r x : ℂ) (n : ℕ)
    (qStirlingSecond whitneySecond : ℕ → ℕ → ℂ)
    (dowlingPolynomial : ℕ → ℂ → ℂ)
    (hq_zero_zero : qStirlingSecond 0 0 = 1)
    (hq_zero_succ : ∀ k : ℕ, qStirlingSecond 0 (k + 1) = 0)
    (hq_succ_zero : ∀ a : ℕ, qStirlingSecond (a + 1) 0 = 0)
    (hq_succ_succ : ∀ a k : ℕ,
      qStirlingSecond (a + 1) (k + 1) =
        q ^ k * qStirlingSecond a k +
          (∑ i ∈ Finset.range (k + 1), q ^ i) * qStirlingSecond a (k + 1))
    (hW_zero_zero : whitneySecond 0 0 = 1)
    (hW_zero_succ : ∀ k : ℕ, whitneySecond 0 (k + 1) = 0)
    (hW_succ_zero : ∀ a : ℕ, whitneySecond (a + 1) 0 = r ^ (a + 1))
    (hW_succ_succ : ∀ a k : ℕ,
      whitneySecond (a + 1) (k + 1) =
        q ^ k * whitneySecond a k +
          (m * (∑ i ∈ Finset.range (k + 1), q ^ i) + r) *
            whitneySecond a (k + 1))
    (hD : ∀ a : ℕ, ∀ y : ℂ,
      dowlingPolynomial a y =
        ∑ k ∈ Finset.range (a + 1), whitneySecond a k * y ^ k) :
    dowlingPolynomial n x =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * r ^ (n - k) *
          ∑ j ∈ Finset.range (k + 1),
            m ^ (k - j) * qStirlingSecond k j * x ^ j := by
  have hW := whitneySecond_eq_of_rec q m r whitneySecond hW_zero_zero hW_zero_succ
    hW_succ_zero hW_succ_succ
  have hDx : dowlingPolynomial n x =
      Polynomial.eval x (qrDowlingPolynomial (QRWhitney.whitneySecond m r q) n) := by
    rw [hD n x, qrDowlingPolynomial, Polynomial.eval_finsetSum]
    simp only [hW, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  rw [hDx]
  exact eval_qrDowlingPolynomial_whitneySecond m r q x n qStirlingSecond
    hq_zero_zero hq_zero_succ hq_succ_zero hq_succ_succ

end MetaMathlibExt
