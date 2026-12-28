/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.NumberTheory.LurothDiophantineApproximation
public import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
public import MathlibExt.NumberTheory.MetricDiophantineApproximation
import MathlibExt.NumberTheory.LurothPowerDimension

/-!
# Dimension of Lüroth power-approximable sets at or above exponent one

`MetaMathlibExt.dimH_lurothWellApproximableSet_rpow_of_one_le` computes the Hausdorff
dimension for real exponents at least one by specializing the nonnegative-exponent theorem.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 5.
-/

namespace MetaMathlibExt

open Filter MeasureTheory
open scoped ENNReal

@[expose] public section

/-- **Cao–Wu–Zhang theorem.** For $x \in (0, 1]$ let $P_n(x)/Q_n(x)$ be the $n$-th Lüroth
convergent of $x$, with Lüroth denominator $Q_n(x)$. For a real number $\tau \ge 1$ let $L(\tau)$
be the set of $x \in (0, 1]$ such that $|x - P_n(x)/Q_n(x)| < Q_n(x)^{-\tau}/Q_n(x)$ for
infinitely many $n$, that is, the set of Lüroth $\psi$-well approximable numbers for
$\psi(q) = q^{-\tau}$. Then the Hausdorff dimension of $L(\tau)$ is $1/(1 + \tau)$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 5 (Cao, Wu, and
Zhang). -/
public theorem dimH_lurothWellApproximableSet_rpow_of_one_le (τ : ℝ) (hτ : 1 ≤ τ) :
    dimH (lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) =
      ENNReal.ofReal (1 / (1 + τ))
    := by
  exact (dimH_hausdorffMeasure_lurothWellApproximableSet_rpow τ
    (zero_le_one.trans hτ)).1

end

end MetaMathlibExt
