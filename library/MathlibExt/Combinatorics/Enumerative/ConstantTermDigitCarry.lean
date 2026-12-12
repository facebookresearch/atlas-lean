/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Carry decomposition for shifted sums of Laurent constant terms

Split the shifts at the first carry out of the last base-`p` digit. Below the split,
use the digit-append law without a carry. Above it, the carry increments `m`, replaces
its trailing block of `p - 1` digits by zeros, and leaves a new last digit.

## References

* Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
  INTEGERS 26 (2026), A22, Lemma 1 (pp. 9–10) and Proposition 4 (pp. 8–9).
  [Paper](https://math.colgate.edu/~integers/aa22/aa22.pdf),
  [DOI: 10.5281/zenodo.18305088](https://doi.org/10.5281/zenodo.18305088).
-/

namespace MetaMathlibExt

open LaurentPolynomial

private theorem linearCombination_digit_decomposition_of_append_digit
    (a : ℕ → ℤ) (a_zero : a 0 = 1) (c : ℕ → ℤ) (h p q m k n₀ n : ℕ)
    (hp : p.Prime) (hph : h < p) (hm : m < p - 1) (hn₀ : n₀ < p)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + n₀)
    (digit : ∀ u d, d < p → a (u * p + d) ≡ a u * a d [ZMOD p]) :
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    let C := min h (p - n₀ - 1)
    b n ≡ a q *
      (a m * a (p - 1) ^ k *
          (∑ i ∈ Finset.range (C + 1), c i * a (n₀ + i)) +
        a (m + 1) *
          (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (i - (p - n₀))))
      [ZMOD p] := by
  intro b C
  have hCp : C ≤ p - n₀ - 1 := min_le_right ..
  have hlow := (linearCombination_no_carry_of_append_digit c C p q m k n₀ n
    hp (by omega) (by omega) hn a_zero digit).1
  let highDigits (j : ℕ) := (q * p + m) * p ^ j + (p ^ j - 1)
  have hdisj : Disjoint (Finset.range (C + 1)) (Finset.Icc (p - n₀) h) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' := Finset.mem_range.mp hi
    have hj' := (Finset.mem_Icc.mp hj).1
    dsimp only [C] at hi'
    omega
  have hunion : Finset.range (C + 1) ∪ Finset.Icc (p - n₀) h = Finset.range (h + 1) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    dsimp only [C]
    omega
  let u := (q * p + m + 1) * p ^ k
  have hpow : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hu : highDigits k + 1 = u := by
    dsimp only [highDigits, u]
    rw [Nat.add_one_mul]
    omega
  -- After the carry the entire trailing block is zero.
  have hzero : a u ≡ a (q * p + m + 1) [ZMOD p] := by
    simpa only [u, Nat.add_zero, a_zero, mul_one] using
      digitAppend_mul_pow_add hp.pos a_zero digit k (q * p + m + 1) 0 (pow_pos hp.pos _)
  have hhigh : a u ≡ a q * a (m + 1) [ZMOD p] := by
    exact hzero.trans (by simpa only [Nat.add_assoc] using digit q (m + 1) (by omega))
  have hcarry : (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (n + i)) ≡ a q * a (m + 1) *
      (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (i - (p - n₀))) [ZMOD p] := by
    rw [Finset.mul_sum]
    apply Int.ModEq.sum
    intro i hi
    have ⟨hstart, hend⟩ := Finset.mem_Icc.mp hi
    have hi' : n₀ + i = p + (i - (p - n₀)) := by omega
    have hshift : n + i = u * p + (i - (p - n₀)) := by
      rw [show n = highDigits k * p + n₀ from hn, Nat.add_assoc, hi', ← Nat.add_assoc,
        ← Nat.add_one_mul, hu]
    rw [hshift]
    have hterm : a (u * p + (i - (p - n₀))) ≡
        a q * a (m + 1) * a (i - (p - n₀)) [ZMOD p] :=
      (digit u _ (by omega)).trans (hhigh.mul_right _)
    simpa only [mul_left_comm] using hterm.mul_left (c i)
  dsimp only [b]
  rw [← hunion, Finset.sum_union hdisj]
  simpa only [C, mul_add, mul_assoc] using hlow.add hcarry

/-- **Digit decomposition of shifted sums of constant terms modulo a prime.** Let $\alpha, \beta,
\gamma$ be integers with $\alpha \ne 0$ or $\gamma \ne 0$, let $a_r$ be the constant term of
$(\alpha x^{-1} + \beta + \gamma x)^r$, let $p$ be a prime, let $h < p$ be a natural number, let
$c_0, c_1, \ldots$ be integers, and let $b_r = \sum_{i=0}^{h} c_i a_{r+i}$. Let $q, k$ be natural
numbers, let $m, n_0 < p$ be natural numbers with $m \ne p - 1$, put
$n = ((qp + m) p^k + p^k - 1) p + n_0$ (in base $p$: the digits of $q$, then $m$, then $k$ digits
$p - 1$, then $n_0$), and let $C = \min(h, p - n_0 - 1)$. Then
$$b_n \equiv a_q \Big( a_m a_{p-1}^k \sum_{i=0}^{C} c_i a_{n_0+i} +
a_{m+1} \sum_{i=p-n_0}^{h} c_i a_{i-(p-n_0)} \Big) \pmod p,$$
where the last sum is empty when $h < p - n_0$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 1. -/
public theorem constantTermLinearCombination_digit_decomposition
    (α β γ : ℤ) (hdegree : α ≠ 0 ∨ γ ≠ 0) (c : ℕ → ℤ)
    (h p q m k n₀ n : ℕ) (hp : p.Prime) (hph : h < p)
    (hm : m < p) (hn₀ : n₀ < p) (hmne : m ≠ p - 1)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + n₀) :
    let a := fun r : ℕ => (linearLaurent α β γ ^ r).coeff 0
    let b := fun r : ℕ => ∑ i ∈ Finset.range (h + 1), c i * a (r + i)
    let C := min h (p - n₀ - 1)
    b n ≡ a q *
      (a m * a (p - 1) ^ k *
          (∑ i ∈ Finset.range (C + 1), c i * a (n₀ + i)) +
        a (m + 1) *
          (∑ i ∈ Finset.Icc (p - n₀) h, c i * a (i - (p - n₀))))
      [ZMOD p] := by
  intro a b C
  -- Preserve the source's named degree assumption; the append law is valid more generally.
  have _ := hdegree
  have hzero : a 0 = 1 := by
    simp only [a, pow_zero, AddMonoidAlgebra.coeff_one_zero]
  exact linearCombination_digit_decomposition_of_append_digit a hzero c h p q m k n₀ n
    hp hph (by omega) hn₀ hn (linearLaurent_append_digit α β γ hp)

/-- **Two-shift carry formula for central trinomial coefficients.** For integers $a$ and $b$,
let $T_r$ be the generalized central trinomial coefficient with parameters $a,b$. Let $p>2$ be
prime and let $n$ be obtained by appending the base-$p$ digit $m<p-1$, then $k$ digits equal to
$p-1$, then $d<p$ to $q$. For integer coefficients $c_0,c_1,c_2$, set $s=p-d$ and
$C=\min(2,s-1)$. Let $H(s)$ be $c_1+b c_2$ if $s=1$, $c_2$ if $s=2$, and zero otherwise. Then
$$
\sum_{i=0}^2 c_i T_{n+i} \equiv
T_q \left(T_m T_{p-1}^k \sum_{i=0}^C c_i T_{d+i} + T_{m+1} H(s)\right) \pmod p.
$$
This is the symmetric, two-shift case of Kohen's Lemma 1 (pp. 9–10), with the carried factor
evaluated at digits $0$ and $1$. -/
public theorem centralTrinomial_two_shift_digit_decomposition
    (a b : ℤ) (c : ℕ → ℤ) (p q m k d n : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hm : m < p - 1) (hd : d < p)
    (hn : n = ((q * p + m) * p ^ k + (p ^ k - 1)) * p + d) :
    let T := centralTrinomial a b
    let s := p - d
    (∑ i ∈ Finset.range 3, c i * T (n + i)) ≡
      T q * (T m * T (p - 1) ^ k * (∑ i ∈ Finset.range (min 2 (s - 1) + 1), c i * T (d + i)) +
        T (m + 1) * (if s = 1 then c 1 + c 2 * b else if s = 2 then c 2 else 0)) [ZMOD p] := by
  intro T s
  have hzero : T 0 = 1 := centralTrinomial_zero a b
  have hone : T 1 = b := centralTrinomial_one a b
  have hcarry : (∑ i ∈ Finset.Icc s 2, c i * T (i - s)) =
      (if s = 1 then c 1 + c 2 * b else if s = 2 then c 2 else 0) := by
    by_cases h₁ : s = 1
    · simp [h₁, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, hzero, hone]
    by_cases h₂ : s = 2
    · simp [h₂, hzero]
    have hs : 2 < s := by dsimp only [s]; omega
    rw [Finset.Icc_eq_empty_of_lt hs, Finset.sum_empty, ite_eq_right h₁, ite_eq_right h₂]
  rw [← hcarry]
  exact linearCombination_digit_decomposition_of_append_digit T hzero c 2 p q m k d n
    hp hp2 hm hd hn (centralTrinomial_append_digit a b hp)

end MetaMathlibExt
