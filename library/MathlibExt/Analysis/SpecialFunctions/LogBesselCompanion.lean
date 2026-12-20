/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The normalized logarithmic companion of a Bessel function

At a positive integer order $n$, Bessel's equation $z^2 u'' + z u' + (z^2 - n^2) u = 0$ has the
regular solution $u_1 = 2^n n! J_n$, and a second solution near the puncture $z = 0$ of the form
$u_2(z) = z^{-n} \sum_j b_j z^j + c \operatorname{Log}(z) u_1(z)$. This file defines the
normalized form of that second solution.

## Main definitions

* `MathlibExt.Analysis.SpecialFunctions.IsNormalizedLogBesselCompanion`: a normalized
  logarithmic companion of the regular Bessel solution.

## Implementation notes

The regular solution is $2^n n!$ times main's `MetaMathlibExt.besselJ` at the real order $n$.
"Near the puncture" is read as follows: there is a radius $r > 0$ such that the series
$\sum_j b_j z^j$ converges on the disc $|z| < r$, so that it is analytic at $0$, and the formula
and the equation hold at every $z$ with $0 < |z| < r$ in the slit plane, where the principal
logarithm `Complex.log` is analytic. The coefficients $b_j$ are indexed by the natural numbers;
the page's convention that coefficients with negative index are zero needs no separate
statement. The definition is made for every natural number $n$; the page fixes $n \ge 1$.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§4.2, pp. 122–124,
  (4.59)–(4.60), (4.66), (4.67)–(4.68) and (4.69)) (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Nat

namespace MathlibExt.Analysis.SpecialFunctions

/-- **Normalization of the logarithmic Bessel companion.** Fix an integer $n \ge 1$. Use the
principal logarithm $-\pi < \arg z < \pi$ near the puncture $z = 0$. For the equation
$$z^2 u'' + z u' + (z^2 - n^2) u = 0,$$
write the normalized regular solution as $u_1(z) = 2^n n! J_n(z) = z^n \sum_{j \ge 0} a_j z^j$, with
$a_0 = 1$. A normalized logarithmic companion here means a solution written as
$$u_2(z) = z^{-n} \sum_{j \ge 0} b_j z^j + c \operatorname{Log}(z) u_1(z), \qquad b_0 = 1.$$
The two coefficient series are analytic at zero. In recurrence formulas, coefficients with
negative index are taken to be zero. Normalizing $b_0$ does not prescribe the coefficient
$b_{2n}$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§4.2, pp. 122–124,
(4.59)–(4.60), (4.66), (4.67)–(4.68) and (4.69)) (not read; unverified)][teschl2012ode]. -/
def IsNormalizedLogBesselCompanion (n : ℕ) (u : ℂ → ℂ) : Prop :=
  ∃ (r : ℝ) (b : ℕ → ℂ) (c : ℂ), 0 < r ∧ b 0 = 1 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun j ↦ b j * z ^ j) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → z ∈ Complex.slitPlane →
      u z = z ^ (-(n : ℤ)) * ∑' j, b j * z ^ j +
          c * Complex.log z * (2 ^ n * (n ! : ℂ) * MetaMathlibExt.besselJ n z) ∧
        z ^ 2 * deriv (deriv u) z + z * deriv u z + (z ^ 2 - (n : ℂ) ^ 2) * u z = 0

end MathlibExt.Analysis.SpecialFunctions
