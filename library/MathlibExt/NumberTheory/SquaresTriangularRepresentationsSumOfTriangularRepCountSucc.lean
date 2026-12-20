/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TriangularRepresentationCompositions
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences
import MathlibExt.RingTheory.PowerSeries.SeriesDivisorCalculus

/-!
# A recurrence for the triangular representation numbers

For an integer `k` let `t_k(n)` be the coefficient of `q^n` in `ψ(q)^k`, where
`ψ(q) = ∑_{m ≥ 0} q^{m(m+1)/2}`, and let `b_m` be the coefficient of `q^m` in `log ψ(q)`
(`triangularLogCoeff`). Then `t_k(n + 1) = ∑_{j=0}^{n} k (j + 1) b_{j+1} t_k(n - j) / (n + 1)`
(`sumOfTriangularRepCount_succ`).

## Implementation notes

The proof goes through Glaisher's divisor function `d_F(m) = ∑_{d ∣ m} (-1)^(d-1) d`. The
recurrence `m ψ_m = ∑_{i=1}^{m} d_F(i) ψ_{m-i}` for the coefficients `ψ_m` of `ψ` is part of
`glaisher_divisors_series_divisor_recurrences`, and `series_divisor_calculus` carries it over to
the inverse of `ψ` and to natural powers, so `m t_k(m) = ∑_{i=1}^{m} k d_F(i) t_k(m - i)` for
every integer `k`. With `d_F(m) = m b_m` (`triangularLogCoeff_mul`), dividing the recurrence at
`m = n + 1` by `n + 1` gives the statement.

## References

* Mateus Alegri and David Christopher, *On Formulas, Recurrences, and Congruences for
  Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS 26 (2026),
  Article A93, Corollary 1 (not read; unverified).
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Recurrence for triangular representation numbers.** For an integer $k$, let $t_k(n)$ be the
coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. For $m \ge 1$
let $b_m = \sum_{d \mid m,\ m/d \text{ odd}} 1/d - \sum_{d \mid m,\ m/d \text{ even}} 1/d$, the
coefficient of $q^m$ in $\log \psi(q)$. Then for every integer $k$ and natural number $n$,

$$t_k(n + 1) = \sum_{j=0}^{n} \frac{k (j + 1)\, b_{j+1}}{n + 1}\, t_k(n - j).$$

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Corollary 1, second recurrence (`integers-2026-A93-cor-1`). -/
public theorem sumOfTriangularRepCount_succ (k : ℤ) (n : ℕ) :
    (sumOfTriangularRepCount k (n + 1) : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        (k : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (n + 1) * sumOfTriangularRepCount k (n - j)
    := by
  classical
  -- the recurrence `m ψ_m = ∑_{i=1}^{m} d_F(i) ψ_{m-i}` of Glaisher's divisor function
  -- `d_F(i) = ∑_{d ∣ i} (-1)^(d-1) d`
  have hA (m : ℕ) : (m : ℤ) * coeff m triangularThetaSeries =
      ∑ i ∈ Finset.Icc 1 m, (∑ d ∈ i.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ)) *
        coeff (m - i) triangularThetaSeries := by
    simp only [coeff_triangularThetaSeries_ncard]
    exact (glaisher_divisors_series_divisor_recurrences m).2.2.2.2.2.2.1
  have hcalc := series_divisor_calculus triangularThetaSeries _ hA
  -- the same recurrence for every integer power `ψ^k`, with `d_F` scaled by `k`
  have hpow (m : ℕ) : (m : ℤ) * sumOfTriangularRepCount k m =
      ∑ i ∈ Finset.Icc 1 m, k * (∑ d ∈ i.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ)) *
        sumOfTriangularRepCount k (m - i) := by
    have hu : (isUnit_triangularThetaSeries.unit : PowerSeries ℤ) = triangularThetaSeries :=
      IsUnit.unit_spec _
    obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp only [sumOfTriangularRepCount, zpow_natCast, Units.val_pow_eq_pow_val, hu]
      exact hcalc.2.2.2 j m
    · have hB : triangularThetaSeries * ((isUnit_triangularThetaSeries.unit⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 :=
        isUnit_triangularThetaSeries.mul_val_inv
      have hrec := (series_divisor_calculus _ _ (hcalc.1 _ hB)).2.2.2 j m
      simp only [sumOfTriangularRepCount, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
      rw [hrec]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  -- divide the recurrence at `n + 1` by `n + 1`, shifting the summation index by one, and use
  -- `d_F(j + 1) = (j + 1) b_(j+1)`
  have hsum : ∑ j ∈ Finset.range (n + 1),
      (k : ℚ) * (j + 1) * triangularLogCoeff (j + 1) / (n + 1) * sumOfTriangularRepCount k (n - j) =
      (∑ i ∈ Finset.Icc 1 (n + 1), (k : ℚ) *
        ((∑ d ∈ i.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) : ℤ) : ℚ) *
          (sumOfTriangularRepCount k (n + 1 - i) : ℚ)) / (n + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.sum_div,
      show n + 1 + 1 - 1 = n + 1 by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show n + 1 - (1 + j) = n - j by omega, show 1 + j = j + 1 by omega,
      ← triangularLogCoeff_mul (j + 1)]
    push_cast
    ring
  rw [hsum, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast hpow (n + 1)

end MetaMathlibExt
