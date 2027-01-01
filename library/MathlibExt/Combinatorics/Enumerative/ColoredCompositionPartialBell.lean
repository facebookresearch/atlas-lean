/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionsDyckPolygons
public import MathlibExt.Combinatorics.Enumerative.CompositionSums
public import MathlibExt.Combinatorics.Enumerative.PartialBellPolynomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerSeries.Basic
import MathlibExt.Combinatorics.Enumerative.BellPolynomialConvolutionRecurrence

/-!
# The Hoggatt–Lind formula for colored compositions

We prove `coloredCompositionCount_eq_partialBell`: for a coloring sequence `γ`, the number
$c_{n,k}(\gamma)$ of colored compositions of $n$ with $k$ parts satisfies
$c_{n,k}(\gamma) = \frac{k!}{n!} B_{n,k}(1!\,\gamma_1, 2!\,\gamma_2, \dots)$, where $B_{n,k}$ is
the partial Bell polynomial. Gil, Hoover, and Shearer recall it, citing Hoggatt and Lind, as
Proposition 1.1 of *Bijections between colored compositions, Dyck paths, and polygon partitions*
(arXiv:2403.04575v1), published in the Journal of Integer Sequences 27 (2024), Article 24.5.2.

## Proof

Both sides are the coefficient of $X^n$ in $C^k$, where $C = \sum_{j \ge 1} \gamma_j X^j$.
Splitting off the first part of a composition gives the recurrence that the coefficients of
$C^{k+1} = C \cdot C^k$ satisfy. The multinomial theorem expands $C^k$ over the multiplicity
vectors $(m_1, m_2, \dots)$ with $\sum_j m_j = k$. Those with $\sum_j j\, m_j = n$ contribute
$\binom{k}{m_1, m_2, \dots} \prod_j \gamma_j^{m_j}$, which is $\frac{k!}{n!}$ times the matching
term of $B_{n,k}(1!\,\gamma_1, 2!\,\gamma_2, \dots)$.
-/

namespace MetaMathlibExt

open Finset PowerSeries

namespace coloredCompositionCount_eq_partialBell

/-- The colored weight of a list of parts, counted only when the list has `k` parts. -/
private def weight (γ : ℕ → ℕ) (k : ℕ) (l : List ℕ) : ℕ :=
  if l.length = k then (l.map γ).prod else 0

private theorem count_eq_sum (γ : ℕ → ℕ) (n k : ℕ) :
    coloredCompositionCount γ n k = ∑ c : Composition n, weight γ k c.blocks := by
  rw [coloredCompositionCount, sum_filter]
  rfl

private theorem count_zero_left (γ : ℕ → ℕ) (k : ℕ) :
    coloredCompositionCount γ 0 k = if k = 0 then 1 else 0 := by
  rw [count_eq_sum, sum_zero]
  rcases k with _ | k <;> simp [weight]

private theorem count_succ_zero (γ : ℕ → ℕ) (n : ℕ) :
    coloredCompositionCount γ (n + 1) 0 = 0 := by
  rw [count_eq_sum, sum_succ]
  simp [weight]

/-- Splitting off the first part: $c_{n+1,k+1} = \sum_{a + b = n} \gamma_{a+1}\, c_{b,k}$. -/
private theorem count_succ_succ (γ : ℕ → ℕ) (n k : ℕ) :
    coloredCompositionCount γ (n + 1) (k + 1) =
      ∑ p ∈ antidiagonal n, γ (p.1 + 1) * coloredCompositionCount γ p.2 k := by
  rw [count_eq_sum, sum_succ]
  refine sum_congr rfl fun p _ => ?_
  rw [count_eq_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [weight, List.length_cons, Nat.add_right_cancel_iff, List.map_cons, List.prod_cons,
    mul_ite, mul_zero]

/-- The power series $C = \sum_{j \ge 1} \gamma_j X^j$. -/
private noncomputable def series (γ : ℕ → ℕ) : ℚ⟦X⟧ :=
  mk fun j => if j = 0 then 0 else (γ j : ℚ)

/-- The coefficient of $X^n$ in $C^k$ is $c_{n,k}(\gamma)$. -/
private theorem coeff_series_pow (γ : ℕ → ℕ) (n k : ℕ) :
    coeff n (series γ ^ k) = coloredCompositionCount γ n k := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | n
    · simp [count_zero_left]
    · simp [count_succ_zero, coeff_one]
  | succ k ih =>
    rcases n with _ | n
    · rw [pow_succ', coeff_mul, count_zero_left]
      simp [series]
    · rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_succ, count_succ_succ]
      simp only [ih]
      simp [series]

end coloredCompositionCount_eq_partialBell

open coloredCompositionCount_eq_partialBell in
/-- **Hoggatt–Lind formula for colored compositions.** Let $\gamma = (\gamma_1, \gamma_2, \dots)$
be a sequence of natural numbers and let $c_{n,k}(\gamma)$ be the number of compositions of $n$
with $k$ parts in which each part $j$ carries one of $\gamma_j$ colors. For all natural numbers
$n$ and $k$, as rational numbers,
$$c_{n,k}(\gamma) = \frac{k!}{n!} B_{n,k}(1! \, \gamma_1, 2! \, \gamma_2, \dots),$$
where $B_{n,k}$ is the partial Bell polynomial (at $n = 0$, both sides equal $1$ for $k = 0$ and
$0$ for $k \ge 1$).

Source: Gil, Hoover, and Shearer, *Bijections Between Colored Compositions, Dyck
Paths, and Polygon Partitions*, Journal of Integer Sequences 27 (2024), Article
24.5.2, Proposition 1 (`jis-2024-24.5.2-prop-1`), citing Hoggatt and Lind.
The source assumes $n \ge 1$; the case $n = 0$ is derived here. -/
public theorem coloredCompositionCount_eq_partialBell (γ : ℕ → ℕ) {n : ℕ}
    (k : ℕ) :
    (coloredCompositionCount γ n k : ℚ) =
      (k.factorial : ℚ) / n.factorial *
        partialBellPolynomial n k (fun j => (j.factorial : ℚ) * γ j) := by
  rw [← coeff_series_pow, series, coeff_pow_mk_eq_factorial_mul_sum_prod_pow_div_factorial]
  exact factorial_mul_sum_prod_pow_div_factorial_eq_partialBellPolynomial (fun j => (γ j : ℚ)) n k

end MetaMathlibExt
