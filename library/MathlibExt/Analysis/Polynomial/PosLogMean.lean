/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The positive logarithmic mean of a polynomial

The positive logarithmic mean of a monic complex polynomial `P` with `P(0) ≠ 0` is the mean of
`log⁺ (|P| / √|P(0)|)` over the unit circle. It is used to bound the angular discrepancy of the
roots of `P`.

## Main definitions

* `Polynomial.posLogMean`: the positive logarithmic mean of a complex polynomial.

## References

* [K. Soundararajan, *Equidistribution of Zeros of Polynomials* (arXiv:1802.06506v1, §1,
  pp. 1–2)][soundararajan2018equidistributionv1]
-/

@[expose] public section

open AddCircle Real

namespace Polynomial

/-- **The positive logarithmic mean of a monic polynomial.** Let $P$ be a monic complex polynomial
of degree $N \ge 1$ with $a_0 = P(0) \ne 0$. For $s \ge 0$ put $\log^+ s = \log(\max\{1, s\})$, so
that $\log^+ 0 = 0$. The positive logarithmic mean of $P$ is

$$h(P) = \frac{1}{2\pi} \int_0^{2\pi} \log^+\left(\frac{|P(e^{it})|}{\sqrt{|a_0|}}\right) \, dt,$$

the integral of $t \mapsto \log^+(|P(e^{it})| / \sqrt{|a_0|})$ for the normalized Haar measure on
$\mathbb{R} / 2\pi\mathbb{Z}$.

The same formula defines $h(P)$ for every complex polynomial $P$. With the convention $x / 0 = 0$,
it gives $h(P) = 0$ when $P(0) = 0$.

Source: [K. Soundararajan, *Equidistribution of Zeros of Polynomials* (arXiv:1802.06506v1, §1,
pp. 1–2)][soundararajan2018equidistributionv1]. -/
noncomputable def posLogMean (P : ℂ[X]) : ℝ :=
  ∫ t : AddCircle (2 * π), log⁺ (‖P.eval (t.toCircle : ℂ)‖ / √‖P.eval 0‖)
    ∂haarAddCircle (hT := ⟨two_pi_pos⟩)

end Polynomial
