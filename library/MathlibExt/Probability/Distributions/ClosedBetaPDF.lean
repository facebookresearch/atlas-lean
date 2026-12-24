/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta

/-!
# A Beta density with one-sided endpoint values

`closedBetaPDF a b` agrees with Mathlib's `betaPDF a b` away from zero and one; at zero and
one it takes the one-sided values that its docstring describes.

## Main definitions

* `ProbabilityTheory.closedBetaPDF`: the Beta density with one-sided values at zero and one.

## Main results

* `ProbabilityTheory.closedBetaPDF_ae`: `closedBetaPDF a b` equals `betaPDF a b` almost
  everywhere for Lebesgue measure.
* `ProbabilityTheory.measurable_closedBetaPDF`: `closedBetaPDF a b` is measurable.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- For real $a,b$, write $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ and $t^+=\max(t,0)$. The value at
$x$ is $\bigl(x^{a-1}(1-x)^{b-1}/B(a,b)\bigr)^+$ for $0<x<1$ and zero for $x<0$ or $x>1$, as for
`betaPDF a b`. At zero it is $(1/B(a,b))^+\cdot0^{a-1}$ and at one $(1/B(a,b))^+\cdot0^{b-1}$,
in the extended nonnegative reals, where $0^c$ is $+\infty$, $1$ or $0$ according as $c<0$, $c=0$
or $c>0$, and $0\cdot\infty=0$. $\Gamma$ is $0$ at $0,-1,-2,\ldots$ and $y/0=0$, so when $a$, $b$ or
$a+b$ is such a point, $B(a,b)=0$ and the value is $0$ everywhere.

Source: N. L. Johnson, S. Kotz and N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
2nd ed., Wiley (1995), ch. 25, for the Beta density; the values at zero and one are this
definition's convention. -/
def closedBetaPDF (a b x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (a - 1)
  else if x = 1 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (b - 1)
  else betaPDF a b x

/-- The Beta density with one-sided endpoint values, `closedBetaPDF a b`, equals `betaPDF a b`
almost everywhere for Lebesgue measure on the real line.

Source: derived here. -/
theorem closedBetaPDF_ae (a b : ℝ) : closedBetaPDF a b =ᵐ[volume] betaPDF a b := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0, Measure.ae_ne (volume : Measure ℝ) 1]
    with x h0 h1
  simp [closedBetaPDF, h0, h1]

/-- The Beta density with the two one-sided endpoint values is measurable on the real line.

Source: derived here. -/
@[fun_prop] theorem measurable_closedBetaPDF (a b : ℝ) : Measurable (closedBetaPDF a b) := by
  unfold closedBetaPDF
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_betaPDFReal a b).ennreal_ofReal)

end ProbabilityTheory
