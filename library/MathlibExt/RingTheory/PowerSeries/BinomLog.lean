/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.BinomialProduct
public import MathlibExt.RingTheory.PowerSeries.KaluzaCoefficientBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Log-convexity of the binomial convolution

A binomially weighted sum over a diagonal of an array can be shifted to the preceding
diagonal. This lets `BinomLog.aggregate` compare three consecutive sums by a pointwise
inequality on just one diagonal.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries MetaMathlibExt
open MathlibExt.Algebra.PowerSeries.KaluzaCoefficientBoundsWanted

namespace BinomLog

/-- The sum of the entries $f(i,n-i)$ of a real array, weighted by $\binom{n}{i}$
for $0 \le i \le n$. -/
def mix (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) * f i (n - i)

/-- The array whose entry at $(i,j)$ is the sum of the two neighbors $f(i+1,j)$ and
$f(i,j+1)$ on the next diagonal of the real array $f$. -/
def step (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := f (i + 1) j + f i (j + 1)

/-- For a real array `f`, the binomial sum on diagonal $n+1$ equals the binomial sum
of `step f` on diagonal $n$. This is `Finset.sum_choose_succ_mul` with the sums combined.
It also follows from `sum_range_choose_mul_eq_sum_range_choose_add` with $m=N=n+1$ and
$a_i=f(i,n+1-i)$.

Source: [The Mathlib Community, *Mathlib* (Finset.sum_choose_succ_mul)][mathlib-v4-36-0]. -/
theorem shift (f : ℕ → ℕ → ℝ) (n : ℕ) : mix f (n + 1) = mix (step f) n := by
  unfold mix
  rw [sum_choose_succ_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add, ← tsub_add_eq_add_tsub (mem_range_succ_iff.mp hi), step, add_comm (f i _)]

/-- Let $f$ be a nonnegative real array, $n$ a natural number and $c \ge 0$. If
$(Tf)^2 \le f\,(c\,T^2 f)$ at each entry on diagonal $i+j=n$, where $T$ is `step`, then
the binomial sums $u_k$ of `mix f` satisfy $u_{n+1}^2 \le u_n(c u_{n+2})$.

Source: [The Mathlib Community, *Mathlib*
(Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul)][mathlib-v4-36-0]. -/
theorem aggregate (f : ℕ → ℕ → ℝ) (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, i + j = n → step f i j ^ 2 ≤ f i j * (c * step (step f) i j)) :
    mix f (n + 1) ^ 2 ≤ mix f n * (c * mix f (n + 2)) := by
  have h₁ (i j : ℕ) : 0 ≤ step f i j := add_nonneg (hf _ _) (hf _ _)
  have h₂ (i j : ℕ) : 0 ≤ step (step f) i j := add_nonneg (h₁ _ _) (h₁ _ _)
  rw [shift f n, shift f (n + 1), shift (step f) n]
  unfold mix
  rw [mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf _ _))
    (fun i _ => mul_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (h₂ _ _))) ?_
  intro i hi
  have bound := h i (n - i) (Nat.add_sub_of_le (mem_range_succ_iff.mp hi))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg (n.choose i : ℝ))).trans_eq (by ring)

/-- **Log-convexity of the binomial convolution.** Let $a,b$ be real formal power series
with strictly positive, log-convex coefficients. For the coefficients
$u_n = \sum_{i=0}^n \binom{n}{i} a_i b_{n-i}$ of `MetaMathlibExt.binomialProduct a b`,
we have $u_{n+1}^2 \le u_n u_{n+2}$ for every natural number $n$. This covers every positive
central index. The formal version without assumptions on the radii of convergence is
derived here.

Source: [Árpád Baricz, Jetro Vesti and Matti Vuorinen, *On Kaluza’s sign criterion for
reciprocal power series* (Theorem 2.11(5) and its proof, p. 9, crediting Davenport and Pólya;
(1.4), p. 2, for log-convexity)][bariczVestiVuorinen2011] (not read; unverified). -/
theorem result (a b : PowerSeries ℝ) (ha : HasPositiveLogConvexCoefficients a)
    (hb : HasPositiveLogConvexCoefficients b) (n : ℕ) :
    coeff (n + 1) (binomialProduct a b) ^ 2 ≤
      coeff n (binomialProduct a b) * coeff (n + 2) (binomialProduct a b) := by
  let f (i j : ℕ) := coeff i a * coeff j b
  have eq (m : ℕ) : coeff m (binomialProduct a b) = mix f m := by
    simp only [coeff_binomialProduct, mix, f, mul_assoc]
  rw [eq, eq, eq]
  have bound := aggregate f n 1 zero_le_one
    (fun i j => mul_nonneg (ha.coeff_pos i).le (hb.coeff_pos j).le)
  rw [one_mul] at bound
  apply bound
  intro i j _
  have h₁ := mul_le_mul_of_nonneg_right (ha.sq_coeff_succ_le i) (sq_nonneg (coeff j b))
  have h₂ := mul_le_mul_of_nonneg_right (hb.sq_coeff_succ_le j) (sq_nonneg (coeff i a))
  dsimp [step, f]
  linear_combination h₁ + h₂

end BinomLog
