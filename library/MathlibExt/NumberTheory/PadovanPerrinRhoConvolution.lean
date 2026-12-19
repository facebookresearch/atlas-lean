/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PadovanPerrinRho
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Finite rho expansion for Padovan–Perrin solutions

For positive `s`, the power series `1 − k₁X^s − k₂X^(s+p)` has constant term `1`.
Multiplying the generating series by this unit isolates the initial data. Dividing
`X^(s+p)` by it gives the rho series and the finite convolution over any commutative ring.
Source: Spreafico, Rachidi and Catarino, INTEGERS 24 (2024), Article A49, Theorem 3.
-/

@[expose] public section

namespace MetaMathlibExt

open PowerSeries

variable {R : Type*}

private noncomputable def rhoSeries [CommRing R]
    (k₁ k₂ : R) (p s : ℕ) : PowerSeries R :=
  mk fun n => padovanPerrinRho k₁ k₂ p s n

private noncomputable def recurrenceDenominator [CommRing R]
    (k₁ k₂ : R) (p s : ℕ) : PowerSeries R :=
  1 - C k₁ * X ^ s - C k₂ * X ^ (s + p)

private theorem coeff_denominator_mul [CommRing R]
    (k₁ k₂ : R) (p s : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (recurrenceDenominator k₁ k₂ p s * f) = coeff n f -
      (if s ≤ n then k₁ * coeff (n - s) f else 0) -
      (if s + p ≤ n then k₂ * coeff (n - (s + p)) f else 0) := by
  simp [recurrenceDenominator, sub_mul, mul_assoc, coeff_X_pow_mul', mul_ite]

private theorem denominator_mul_rho [CommRing R] (k₁ k₂ : R) (p s : ℕ) (hs : 0 < s) :
    recurrenceDenominator k₁ k₂ p s * rhoSeries k₁ k₂ p s = X ^ (s + p) := by
  ext n
  rw [coeff_denominator_mul, coeff_X_pow]
  simp only [rhoSeries, coeff_mk]
  by_cases hn : n < s + p
  · rw [padovanPerrinRho_of_lt k₁ k₂ p s n hn,
      padovanPerrinRho_of_lt k₁ k₂ p s (n - s) (by omega),
      ite_eq_right (by omega : ¬s + p ≤ n), ite_eq_right (by omega : n ≠ s + p)]
    split_ifs <;> ring
  · by_cases he : n = s + p
    · subst n
      rw [padovanPerrinRho_self k₁ k₂ p s hs,
        padovanPerrinRho_of_lt k₁ k₂ p s (s + p - s) (by omega),
        padovanPerrinRho_of_lt k₁ k₂ p s (s + p - (s + p)) (by omega)]
      simp
    · have hrec := padovanPerrinRho_add_succ k₁ k₂ p s (n - (s + p) - 1) hs
      rw [show n - (s + p) - 1 + (s + p) + 1 = n by omega,
        show n - (s + p) - 1 + p + 1 = n - s by omega,
        show n - (s + p) - 1 + 1 = n - (s + p) by omega] at hrec
      rw [ite_eq_left (by omega : s ≤ n), ite_eq_left (by omega : s + p ≤ n),
        ite_eq_right he, hrec]
      ring

/-- **Combinatorial expression of the Padovan–Perrin sequences.** Let $R$ be a commutative ring,
let $k_1, k_2 \in R$, let $p \in \mathbb{N}$ and $s \ge 1$, and let $v \colon \mathbb{N} \to R$
satisfy $v(n + s + p) = k_1 v(n + p) + k_2 v(n)$ for every $n$. For $0 \le m \le s + p - 1$ put
$A_m = k_2 v(m) + k_1 v(m + p)$ if $m < s$ and $A_m = k_2 v(m)$ if $m \ge s$. Let $\rho(N, s + p)$
be the Padovan–Perrin coefficient: $0$ for $N < s + p$, and for $N \ge s + p$ the sum of
$\binom{a+b}{a} k_1^a k_2^b$ over all $a, b \ge 0$ with $s a + (s + p) b = N - (s + p)$. Then for
every $n \ge s + p$,
$$v(n) = \sum_{m=0}^{s+p-1} \rho(n - m, s + p)\, A_m.$$

The paper prints the constraint in $\rho$ as $s a + (s + p) b = N - (s + p - 1)$, and with it the
identity fails (for $k_1 = k_2 = 1$, $p = 1$, $s = 2$ the printed $\rho(4, 3)$ is $1$ instead of
$0$); the constraint used here is the one of the paper's general formula (12).

Source: Elen Viviani Pereira Spreafico, Mustapha Rachidi, and Paula Maria Machado Cruz Catarino,
*On a Model of (k;p;s)-Generalized Padovan-Perrin and Fibonacci Fundamental System*, INTEGERS 24
(2024), Article A49, Theorem 3 (`integers-2024-A49-thm-3`).
The source assumes $p \ge 1$; the case $p = 0$ is derived here. -/
theorem padovanPerrin_eq_sum_rho [CommRing R] (k₁ k₂ : R) (p s : ℕ)
    (hs : 0 < s) (v : ℕ → R) (hv : (padovanPerrinRecurrence k₁ k₂ p s).IsSolution v) (n : ℕ)
    (hn : s + p ≤ n) :
    v n = ∑ m ∈ Finset.range (s + p), padovanPerrinRho k₁ k₂ p s (n - m) *
      (k₂ * v m + if m < s then k₁ * v (m + p) else 0) := by
  let r := s + p
  let G : PowerSeries R := mk v
  let I : PowerSeries R := mk fun j => if j < r then v j else 0
  let A : PowerSeries R := mk fun j => if j < r then
    k₂ * v j + if j < s then k₁ * v (j + p) else 0 else 0
  let D := recurrenceDenominator k₁ k₂ p s
  have hrec (j : ℕ) : v (j + (s + p)) = k₁ * v (j + p) + k₂ * v j :=
    (padovanPerrinRecurrence_isSolution_iff k₁ k₂ p s hs v).mp hv j
  have hden : D * (G - I) = X ^ r * A := by
    ext j
    rw [mul_sub, map_sub, coeff_denominator_mul, coeff_denominator_mul, coeff_X_pow_mul']
    simp only [G, I, A, coeff_mk, show s + p = r from rfl]
    by_cases hj : j < r
    · simp only [ite_eq_left hj, ite_eq_left (by omega : j - s < r),
        ite_eq_right (by omega : ¬r ≤ j)]
      ring
    · have hjr : r ≤ j := Nat.le_of_not_gt hj
      have hsr : s ≤ j := by dsimp [r] at hjr; omega
      have hvj : v j = k₁ * v (j - s) + k₂ * v (j - r) := by
        have h := hrec (j - r)
        rw [show j - r + (s + p) = j by dsimp [r] at hjr ⊢; omega,
          show j - r + p = j - s by dsimp [r] at hjr ⊢; omega] at h
        exact h
      simp only [ite_eq_right hj, ite_eq_left hsr,
        ite_eq_left hjr, hvj]
      by_cases ht : j - r < r
      · simp only [ite_eq_left ht]
        by_cases hu : j - r < s
        · simp only [ite_eq_left hu, ite_eq_left (by dsimp [r] at *; omega : j - s < r),
            show j - r + p = j - s by dsimp [r] at *; omega]
          ring
        · simp only [ite_eq_right hu, ite_eq_right (by dsimp [r] at *; omega : ¬j - s < r)]
          ring
      · simp only [ite_eq_right ht, ite_eq_right (by dsimp [r] at *; omega : ¬j - s < r)]
        ring
  have hunit : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [D, recurrenceDenominator, hs.ne'])
  have heq : G - I = A * rhoSeries k₁ k₂ p s := hunit.mul_left_cancel (by
    calc
      D * (G - I) = X ^ r * A := hden
      _ = A * (D * rhoSeries k₁ k₂ p s) := by
        rw [show D * rhoSeries k₁ k₂ p s = X ^ r from denominator_mul_rho k₁ k₂ p s hs]
        ring
      _ = D * (A * rhoSeries k₁ k₂ p s) := by ring)
  have hc := congrArg (coeff n) heq
  rw [map_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [G, I, A, rhoSeries, coeff_mk, ite_eq_right (by omega : ¬n < r), sub_zero] at hc
  rw [hc]
  symm
  calc
    _ = ∑ j ∈ Finset.range r,
        (if j < r then k₂ * v j + if j < s then k₁ * v (j + p) else 0 else 0) *
          padovanPerrinRho k₁ k₂ p s (n - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (Finset.mem_range.mp hj)]
      ring
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by dsimp [r]; omega))
      intro j _ hj
      rw [ite_eq_right (by simpa only [Finset.mem_range] using hj), zero_mul]

end MetaMathlibExt
