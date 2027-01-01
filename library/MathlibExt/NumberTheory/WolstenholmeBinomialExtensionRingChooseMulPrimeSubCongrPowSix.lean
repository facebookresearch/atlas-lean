/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.WolstenholmeBinomialCongruence

/-!
# The congruence for prime-multiple binomial coefficients modulo the sixth power

For a prime `p ≥ 11`, a natural number `k`, and an integer `n`,
`MetaMathlibExt.ringChoose_mul_prime_sub_congr_pow_six` gives equality when
`Ring.choose n 6 = 0`, and otherwise gives the sixth-power congruence with the
additional valuation of `Ring.choose n 6`. The proof evaluates the first five
finite differences and applies `ringChoose_mul_prime_sub_congr_sum_d`.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Proposition 5
(`integers-2026-A32-prop-5`).
-/

namespace MetaMathlibExt

open Finset Polynomial

private lemma mixed_choose (x : ℚ) (j k i : ℕ) (hij : i ≤ j) :
    (j.choose i : ℚ) * Ring.choose x j *
        (if i ≤ k then Ring.choose (x - j) (k - i) else 0) =
      Ring.choose x k * Ring.choose (k : ℚ) i * Ring.choose (x - k) (j - i) := by
  by_cases hik : i ≤ k
  · let t := j + (k - i)
    have hjt : j ≤ t := by omega
    have hkt : k ≤ t := by omega
    have hnat : j.choose i * t.choose j = k.choose i * t.choose k := by
      rw [mul_comm (j.choose i), Nat.choose_mul hij, mul_comm (k.choose i), Nat.choose_mul hik]
      rw [show t - i = (j - i) + (k - i) by omega, Nat.choose_symm_add]
    have hj := Ring.choose_smul_choose x hjt
    have hk := Ring.choose_smul_choose x hkt
    simp only [nsmul_eq_mul, show t - j = k - i by omega] at hj
    simp only [nsmul_eq_mul, show t - k = j - i by omega] at hk
    simp only [ite_eq_left hik, Ring.choose_natCast]
    calc
      _ = (j.choose i : ℚ) * ((t.choose j : ℚ) * Ring.choose x t) := by rw [hj]; ring
      _ = (k.choose i : ℚ) * ((t.choose k : ℚ) * Ring.choose x t) := by
        rw [← mul_assoc, ← Nat.cast_mul, hnat, Nat.cast_mul, mul_assoc]
      _ = _ := by rw [hk]; ring
  · simp [hik, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : k < i)]
public theorem weighted_row (b : ℕ → ℕ → ℚ) (x : ℚ) (l j k : ℕ) (hjl : j ≤ l) :
    Ring.choose x l * (l.choose j : ℚ) *
        (∑ i ∈ range (j + 1), b j i *
          (if i ≤ k then Ring.choose (x - j) (k - i) else 0)) =
      Ring.choose x k * Ring.choose (x - j) (l - j) *
        ∑ i ∈ range (j + 1), b j i / (j.choose i : ℚ) *
          Ring.choose (k : ℚ) i * Ring.choose (x - k) (j - i) := by
  rw [mul_comm (Ring.choose x l), ← nsmul_eq_mul, Ring.choose_smul_choose x hjl,
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have hc : (j.choose i : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hij
  have h := mixed_choose x j k i hij
  have hdiv : Ring.choose x j * (if i ≤ k then Ring.choose (x - j) (k - i) else 0) =
      Ring.choose x k * Ring.choose (k : ℚ) i * Ring.choose (x - k) (j - i) /
        (j.choose i : ℚ) := by
    apply (eq_div_iff hc).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  calc
    _ = b j i * Ring.choose (x - j) (l - j) *
        (Ring.choose x j * (if i ≤ k then Ring.choose (x - j) (k - i) else 0)) := by ring
    _ = _ := by rw [hdiv]; ring
private lemma sum_d_five (p k : ℕ) (x : ℚ) :
    let b : ℕ → ℕ → ℚ := fun j i => ((j * p).choose (i * p) : ℚ)
    let c : ℕ → ℚ := fun j => ∑ i ∈ range (j + 1), b j i *
      (if i ≤ k then Ring.choose (x - j) (k - i) else 0)
    let K : ℚ := k
    ∑ l ∈ Icc 1 5, Ring.choose x l *
      ∑ j ∈ range (l + 1), (-1) ^ (l - j) * (l.choose j : ℚ) * c j =
      K * (x - K) / 2 * Ring.choose x k *
        ((x - 6) * (x ^ 2 - x * K - 6 * x + K ^ 2 + 15) / 12 +
          (5 - x) * (4 - x) * (3 - x) / 6 * b 2 1 + (x - 2) * (x - 5) * (x - 4) / 6 * b 3 1 +
          (2 * K ^ 2 - 2 * K * x + x ^ 2 - 3 * x + 4) * (5 - x) / 12 * b 4 1 +
          (K + 1 - x) * (K - 1) * (x - 5) / 12 * b 4 2 +
          (x - 4) * (3 * K ^ 2 - 3 * K * x + x ^ 2 - 2 * x + 3) / 60 * b 5 1 +
          (x - K - 1) * (K - 1) * (x - 4) / 60 * b 5 2) := by
  intro b c K
  have bz (j : ℕ) : b j 0 = 1 := by simp [b]
  have bs (j : ℕ) : b j j = 1 := by simp [b]
  have symm (j i : ℕ) (hi : i ≤ j) : b j (j - i) = b j i := by
    have h := Nat.choose_symm (n := j * p) (k := i * p) (Nat.mul_le_mul_right p hi)
    simpa only [b, Nat.sub_mul] using congrArg (fun z : ℕ => (z : ℚ)) h
  have h32 : b 3 2 = b 3 1 := symm 3 1 (by decide)
  have h43 : b 4 3 = b 4 1 := symm 4 1 (by decide)
  have h54 : b 5 4 = b 5 1 := symm 5 1 (by decide)
  have h53 : b 5 3 = b 5 2 := symm 5 2 (by decide)
  calc
    _ = ∑ l ∈ Icc 1 5, ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) *
        (Ring.choose x l * (l.choose j : ℚ) * c j) := by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ l ∈ Icc 1 5, ∑ j ∈ range (l + 1), (-1 : ℚ) ^ (l - j) *
        (Ring.choose x k * Ring.choose (x - j) (l - j) *
          ∑ i ∈ range (j + 1), b j i / (j.choose i : ℚ) *
            Ring.choose (k : ℚ) i * Ring.choose (x - k) (j - i)) := by
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j hj
      dsimp only [c]
      rw [weighted_row b x l j k (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = _ := by
      rw [show Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
      norm_num [sum_range_succ, bz, bs, h32, h43, h54, h53, Nat.choose]
      simp only [Ring.choose_eq_smul, descPochhammer_succ_right,
        descPochhammer_zero, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
        smul_eq_mul, K]
      norm_num [Nat.factorial]
      ring

@[expose] public section

/-- **The congruence for $\binom{np}{kp}$ modulo $p^6$.** Let $p \ge 11$ be a prime, let $k$ be a
natural number and let $n$ be an integer. For an integer $x$ and a natural number $r$ write
$\binom{x}{r} = x(x-1)\cdots(x-r+1)/r!$, and let $v_p$ be the $p$-adic valuation on
$\mathbb{Q}$. Put $C_{00} = (n-6)(n^2 - nk - 6n + k^2 + 15)/12$,
$C_{21} = (5-n)(4-n)(3-n)/6$, $C_{31} = (n-2)(n-5)(n-4)/6$,
$C_{41} = (2k^2 - 2kn + n^2 - 3n + 4)(5-n)/12$, $C_{42} = (k+1-n)(k-1)(n-5)/12$,
$C_{51} = (n-4)(3k^2 - 3kn + n^2 - 2n + 3)/60$ and $C_{52} = (n-k-1)(k-1)(n-4)/60$, and let
$$
X = \binom{np}{kp} - \binom{n}{k} - \frac{k(n-k)}{2} \binom{n}{k} \Big(C_{00} +
\sum_{j=2}^{5} \sum_{i=1}^{\lfloor j/2 \rfloor} C_{ji} \binom{jp}{ip}\Big).
$$
Then either $X = 0$, or $\binom{n}{6} \ne 0$ and $v_p(X) \ge 6 + v_p\big(\binom{n}{6}\big)$; that
is, $X \equiv 0 \pmod{p^{6+v_p(\binom{n}{6})}}$, and $X = 0$ when $\binom{n}{6} = 0$.

The paper allows $n \in \mathbb{Z}_p$; only integers $n$ are covered here.

Source: Walid Kehila, *An Extension of Wolstenholme's Theorem by Binomial
Coefficients*, INTEGERS 26 (2026), Article A32, Proposition 5
(`integers-2026-A32-prop-5`). -/
public theorem ringChoose_mul_prime_sub_congr_pow_six (p k : ℕ) (n : ℤ) (hp : p.Prime)
    (hp11 : 11 ≤ p) :
    let C : ℤ → ℕ → ℚ := fun x r => ((Ring.choose x r : ℤ) : ℚ)
    let b : ℕ → ℕ → ℚ := fun j i => ((j * p).choose (i * p) : ℚ)
    let N : ℚ := n
    let K : ℚ := k
    let X : ℚ := C (n * p) (k * p) - C n k -
      K * (N - K) / 2 * C n k *
        ((N - 6) * (N ^ 2 - N * K - 6 * N + K ^ 2 + 15) / 12 +
          (5 - N) * (4 - N) * (3 - N) / 6 * b 2 1 + (N - 2) * (N - 5) * (N - 4) / 6 * b 3 1 +
          (2 * K ^ 2 - 2 * K * N + N ^ 2 - 3 * N + 4) * (5 - N) / 12 * b 4 1 +
          (K + 1 - N) * (K - 1) * (N - 5) / 12 * b 4 2 +
          (N - 4) * (3 * K ^ 2 - 3 * K * N + N ^ 2 - 2 * N + 3) / 60 * b 5 1 +
          (N - K - 1) * (K - 1) * (N - 4) / 60 * b 5 2)
    X = 0 ∨ (C n 6 ≠ 0 ∧ 6 + padicValRat p (C n 6) ≤ padicValRat p X)
    := by
  have hmap (z : ℤ) (r : ℕ) : ((Ring.choose z r : ℤ) : ℚ) = Ring.choose (z : ℚ) r :=
    Ring.map_choose (Int.castRingHom ℚ) z r
  have h := ringChoose_mul_prime_sub_congr_sum_d p 5 k n hp (by omega)
  have hsum := sum_d_five p k (n : ℚ)
  dsimp only at h hsum
  simp only [mul_ite, mul_zero] at hsum
  simp only [hmap, Int.cast_sub, Int.cast_natCast, Ring.choose_natCast] at h
  rw [hsum] at h
  simpa only [hmap, Nat.reduceAdd, Nat.cast_ofNat] using h

end

end MetaMathlibExt
