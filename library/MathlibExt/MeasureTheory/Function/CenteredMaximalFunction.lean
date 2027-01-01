/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The centered maximal function relative to a Radon measure

The centered maximal function of a function $f$ with respect to a measure $\mu$ on
$\mathbb R^n$: $M_\mu f(x) = \sup_{r > 0} \mu(C(x, r))^{-1} \int_{C(x, r)} |f| \, d\mu$, where
$C(x, r)$ is the closed ball. The page takes a positive Radon measure, a locally integrable
function and a point of the support of $\mu$.

## Main definitions

* `MathlibExt.MeasureTheory.CenteredMaximalFunction.centeredMaximal`: the centered maximal
  function $M_\mu f(x)$.

## Implementation notes

Euclidean space $\mathbb R^n$ is `E n = EuclideanSpace ℝ (Fin n)` of
`MathlibExt.Analysis.SobolevMorrey`, with its Borel σ-algebra and the Euclidean distance. Each
average is the real number `(∫ y in closedBall x r, |f y| ∂μ) / μ.real (closedBall x r)`, sent to
`ℝ≥0∞` by `ENNReal.ofReal`, and the supremum over `0 < r` is taken in `ℝ≥0∞`. The averages use
the closed balls `Metric.closedBall x r`.

The page's assumptions are not arguments, since the formula does not use them: $n \ge 1$; $\mu$
a positive Radon measure, that is, a Borel measure finite on compact sets (on $\mathbb R^n$ these
are exactly the measures with `MeasureTheory.Measure.Regular`, by
`MeasureTheory.isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts` and
`MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`); $f$
$\mu$-measurable and integrable on compact sets; and $x$ in the support, where every open ball
`Metric.ball x r` with `0 < r` has positive measure. Under them every average is a finite integral
divided by a positive finite measure, hence a nonnegative real number, and the supremum lies in
$[0, \infty]$. Outside them the Lean value follows Mathlib's conventions,
which the page does not consider: division by zero gives zero, `Measure.real` of a set of infinite
measure is zero, and the Bochner integral of a non-integrable function is zero.

Main has relatives that are not this object:
`MathlibExt.MeasureTheory.HardyLittlewoodMaximalReal.hlMaximal` (the Hardy–Littlewood maximal
function on the real line with Lebesgue measure, by intervals), the maximal function
$\sup_{r > 0} \mu(B(x, r)) / m_n(B(x, r))$ of a measure with respect to Lebesgue measure stated
inside `MathlibExt.MeasureTheory.Measure.SingularMeasureMaximalFunction`, the dyadic maximal
functions of `MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal` and
`MathlibExt.Analysis.HarmonicAnalysis.VectorValuedMaximal`, and the maximal functions in
`MathlibExt.MeasureTheory.Function.MaximalFunctionAeTendstoZero`. Mathlib has no
Hardy–Littlewood maximal function.

## References

* [Kinnunen, *Real Analysis* (§4.5, the display before Theorem 4.36, p. 111; §4.1,
  Definition 4.1, p. 86, and Theorem 4.2, p. 87; §4.2, proof of Lemma 4.16,
  p. 98)][kinnunen2026real] (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.MeasureTheory.CenteredMaximalFunction

open _root_.MeasureTheory Metric
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal

/-- **Centered maximal function relative to a Radon measure.** Let $\mu$ be a measure on the Borel
sets of $\mathbb R^n$ and let $f \colon \mathbb R^n \to \mathbb R$. Write
$C(x, r) = \{y \in \mathbb R^n : \lVert y - x \rVert \le r\}$ for the closed ball. The centered
maximal function of $f$ at $x \in \mathbb R^n$ is

$$
M_\mu f(x) = \sup_{r > 0} \frac{1}{\mu(C(x, r))} \int_{C(x, r)} |f(y)| \, d\mu(y).
$$

The definition does not need the page's assumptions that $n \ge 1$, that $\mu$ is a positive
Radon measure (a Borel measure finite on compact sets), that $f$ is $\mu$-measurable with
$\int_K |f| \, d\mu < \infty$ for every compact set $K$, and that $x$ lies in the support of $\mu$
(every open ball about $x$ has positive $\mu$-measure). The supremum may be infinite.

Source: [Kinnunen, *Real Analysis* (§4.5, the display before Theorem 4.36, p. 111; §4.1,
Definition 4.1, p. 86, and Theorem 4.2, p. 87; §4.2, proof of Lemma 4.16,
p. 98)][kinnunen2026real] (not read; unverified) -/
noncomputable def centeredMaximal {n : ℕ} (μ : Measure (E n)) (f : E n → ℝ) (x : E n) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal ((∫ y in closedBall x r, |f y| ∂μ) / μ.real (closedBall x r))

end MathlibExt.MeasureTheory.CenteredMaximalFunction
