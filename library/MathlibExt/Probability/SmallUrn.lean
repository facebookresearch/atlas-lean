/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Strictly balanced small urns

A draw adds one row of a real replacement matrix to the configuration. This file defines
the filtered process with its normalized eigenbasis and the matrix in the fluctuation law.
The total mass grows by the leading eigenvalue at each step.
-/

@[expose] public section

open MeasureTheory Matrix

namespace ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ}

/-- **Strictly balanced small urn.** On a filtered probability space with law $P$ and history
$\mathcal F_n$, the adapted row $C_n$ records the masses of $d+1$ colors indexed from zero.
The initial total is a fixed $t_0>0$. Almost surely all configurations are nonnegative with
positive total, and draw $D_n$, observed by time $n+1$, adds row $D_n$ of the real replacement
matrix $R$ to $C_n$ to give $C_{n+1}$. This is tenability along the process, even when entries
of $R$ are negative. Given $\mathcal F_n$, each color is drawn with probability equal to its
share of the mass.

The columns of the real matrix $U$ form a right eigenbasis of $R$ with inverse matrix $V$.
The eigenvalues $a_i$ are nonincreasing, $a_0>0$, and $2a_i<a_0$ for every $i>0$.
Column zero of $U$ consists of ones and row zero of $V$ is a probability vector.

Source: [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and
pitchforks for random phylogenetic trees* (Eqs. (1)–(7), assumptions (A1)–(A4))
(not read; unverified)][choi2021cherries]. -/
structure IsSmallUrn (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m)
    (C : ℕ → Ω → Fin (d + 1) → ℝ) (D : ℕ → Ω → Fin (d + 1)) (t₀ : ℝ)
    (R U V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : Fin (d + 1) → ℝ) : Prop where
  adapted : Adapted ℱ C
  observed : ∀ n, Measurable[ℱ (n + 1)] (D n)
  initial : ∀ᵐ ω ∂P, ∑ i, C 0 ω i = t₀
  tenable : ∀ᵐ ω ∂P, ∀ n, 0 ≤ C n ω ∧ 0 < ∑ i, C n ω i
  draw : ∀ n i, condExp (ℱ n) P ({ω | D n ω = i}.indicator fun _ => (1 : ℝ)) =ᵐ[P]
    fun ω => C n ω i / ∑ j, C n ω j
  update : ∀ᵐ ω ∂P, ∀ n, C (n + 1) ω = C n ω + R (D n ω)
  inverse : V * U = 1
  eigen : R * U = U * diagonal a
  sorted : Antitone a
  positive : 0 < a 0
  small : ∀ i ≠ 0, 2 * a i < a 0
  right : ∀ i, U i 0 = 1
  left : 0 ≤ V 0 ∧ ∑ i, V 0 i = 1

/-- **Total mass of a strictly balanced small urn.** For an urn with fixed initial total $t_0$
whose leading eigenvalue is $a_0$, almost surely the sum of its color masses after $n$ draws
is $t_0+n a_0$ for every natural number $n$.

Source: [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and
pitchforks for random phylogenetic trees* (assumption (A3))
(not read; unverified)][choi2021cherries]. -/
theorem IsSmallUrn.total {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m}
    {C : ℕ → Ω → Fin (d + 1) → ℝ} {D : ℕ → Ω → Fin (d + 1)} {t₀ : ℝ}
    {R U V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {a : Fin (d + 1) → ℝ}
    (h : IsSmallUrn P ℱ C D t₀ R U V a) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∑ i, C n ω i = t₀ + n * a 0 := by
  have rowSum (i) : ∑ j, R i j = a 0 := by
    have he : (R * U) i 0 = (U * diagonal a) i 0 := by rw [h.eigen]
    rw [mul_diagonal] at he
    simpa [Matrix.mul_apply, h.right] using he
  filter_upwards [h.initial, h.update] with ω h₀ hstep n
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [hstep n]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih, rowSum, Nat.cast_succ, add_mul,
      one_mul, add_assoc]

/-- **Small-urn covariance formula.** For real square matrices $U,V$ of size $d+1$ and real
numbers $a_0,\ldots,a_d$, write $u_i$ for column $i$ of $U$ and $v_i$ for row $i$ of $V$.
The matrix is

$$\sum_{i,j=1}^d \frac{a_0 a_i a_j}{a_0-a_i-a_j}
  (u_i^\top \operatorname{diag}(v_0) u_j)\,v_i^\top v_j.$$

The sum is zero for $d=0$. Division by zero gives zero; for a strictly balanced small urn all
these denominators are positive.

Source: [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and
pitchforks for random phylogenetic trees* (Theorem 2) (not read; unverified)][choi2021cherries]. -/
noncomputable def smallUrnCovariance (U V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (a : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    (a 0 * a i.succ * a j.succ / (a 0 - a i.succ - a j.succ) *
      (∑ k, U k i.succ * V 0 k * U k j.succ)) • vecMulVec (V i.succ) (V j.succ)

end ProbabilityTheory
