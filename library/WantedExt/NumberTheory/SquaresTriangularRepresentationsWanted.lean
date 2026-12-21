/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Inverse

public import MathlibExt.NumberTheory.SquareRepresentationCongruences
public import MathlibExt.NumberTheory.SquareRepresentationWindow
public import MathlibExt.NumberTheory.SquareTriangularRepresentationDivisibility
public import MathlibExt.NumberTheory.TriangularRepresentationCompositions
public import MathlibExt.NumberTheory.TriangularRepresentationWindow
public import MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot
public import MathlibExt.NumberTheory.SquaresTriangularRepresentationsRepCountNeZeroOfWindow
public import MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfTriangularRepCountSucc

/-!
# Congruences for representations as sums of squares and triangular numbers

Statements from Alegri and Christopher, *On Formulas, Recurrences, and
Congruences for Representations of Integers as Sums of Squares and Triangular
Numbers*, INTEGERS 26 (2026), Article A93. With `θ(q) = ∑_{m ∈ ℤ} q^{m²}` and
`ψ(q) = ∑_{m ≥ 0} q^{m(m+1)/2}`, `r_k(n)` and `t_k(n)` are the coefficients of
`q^n` in `θ(q)^k` and `ψ(q)^k`: for `k ≥ 1` the numbers of representations of `n`
as an ordered sum of `k` squares of integers and of `k` triangular numbers. The
source treats them as polynomials in `k` (`n! r_k(n), n! t_k(n) ∈ ℤ[k]`) and
evaluates at arbitrary integers `k` (e.g. `k + r p` with `r ∈ ℤ`); here `k ∈ ℤ`
through the integer powers of the units `θ` and `ψ` of `ℤ⟦q⟧`, which agree with
those polynomial values. The integer-root theorem for sums of squares,
`sumOfSquaresRepCount_integer_root`, is proved in
`MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfSquaresRepCountIntegerRoot`, and the
recurrence `sumOfTriangularRepCount_succ` in
`MathlibExt.NumberTheory.SquaresTriangularRepresentationsSumOfTriangularRepCountSucc`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Triangular representation numbers with one summand.** For an integer $k$, let $t_k(n)$ be the
coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. Then for every
natural number $n$, $t_1(n)$ equals the coefficient of $q^n$ in $\psi(q)$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Section 1. -/
public theorem sumOfTriangularRepCount_one (n : ℕ) :
    sumOfTriangularRepCount 1 n = PowerSeries.coeff n triangularThetaSeries := by
  simp [sumOfTriangularRepCount]

/-- **First logarithmic coefficients of the triangular theta series.** The logarithmic
coefficients $b_n$ of the triangular theta series satisfy $b_1 = 1$, $b_2 = -1/2$ and
$b_3 = 4/3$; this matches the expansion
$\log(1 + q + q^3 + \cdots) = q - q^2/2 + 4q^3/3 + \cdots$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 and its proof. -/
public theorem triangularLogCoeff_small :
    triangularLogCoeff 1 = 1 ∧ triangularLogCoeff 2 = -1 / 2 ∧ triangularLogCoeff 3 = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [triangularLogCoeff]
    with_unfolding_all decide

end

end MetaMathlibExt
