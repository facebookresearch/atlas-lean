/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Rational multivariate formal power series

A formal power series is rational when it is a quotient of two polynomials whose denominator does
not vanish at the origin.

## Main definitions

* `MvPowerSeries.IsRational`: the predicate, for power series over a field in any set of variables.

## References

* [J. Denef and L. Lipshitz, *Algebraic power series and diagonals*
  (§6)][denef1987algebraicDiagonals]
-/

@[expose] public section

namespace MvPowerSeries

/-- **Rational formal power series at the origin.** Let $K$ be a field and let $\sigma$ be a set of
variables. A formal power series $F$ over $K$ in the variables $x_i$, $i \in \sigma$, is
*rational* if there are polynomials $A$ and $B$ over $K$ in the same variables such that

$$B(0) \ne 0 \qquad\text{and}\qquad BF = A$$

in the ring of formal power series, where $B(0)$ is the constant coefficient of $B$. The numerator
$A$ may be zero. Taking $K = \mathbb{C}$ and $\sigma = \{1, \dots, d\}$ with $d \ge 1$ gives the
rational series in $\mathbb{C}[[x_1, \dots, x_d]]$.

Source: [J. Denef and L. Lipshitz, *Algebraic power series and diagonals*, Journal of Number Theory
26 (1987), 46–67 (§6, rational series in the diagonal construction)][denef1987algebraicDiagonals]
(not read; unverified). -/
def IsRational {σ K : Type*} [Field K] (F : MvPowerSeries σ K) : Prop :=
  ∃ A B : MvPolynomial σ K, MvPolynomial.constantCoeff B ≠ 0 ∧
    (B : MvPowerSeries σ K) * F = (A : MvPowerSeries σ K)

end MvPowerSeries
