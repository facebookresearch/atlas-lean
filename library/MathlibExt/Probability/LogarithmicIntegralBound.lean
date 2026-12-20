/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from openai/math at
3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/OAI/Probability/GaussianReplacement/ActualRow.lean`, lines 278–283: the statement of
  `OAI.CurrentProjection.log_bound_consequences`.
* `lean/ComparatorChallenges/GaussianReplacement.lean`, lines 133–140: the definitions of
  `logPositive`, `logNegative` and `extendedLogExpectation`.

Changes: the three definitions are written out in the statement, with Mathlib's `Real.posLog` for
`logPositive` and an explicit maximum with zero in `logNegative`; the conclusions form one flat
conjunction; and the proof is not taken from the source.

Licensed under the Apache License, Version 2.0 (see `lean/LICENSE` in openai/math).
Authors: OpenAI (project attribution in the pinned `lean/formalization.yaml`).
No specific copyright holder is named in the cited files or applicable license notices.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Consequences of a logarithmic integral bound

Consequences of a bound on a logarithmic integral of a measurable function with values in
$[0,\infty]$ (`WantedExt.Probability.log_integral_bound_consequences`).

## Implementation notes

The proof uses $\log^+x\le\log(1+x)$ for real $x\ge0$ (`Real.posLog_le_log_one_add`): the
function $\log^+f$ is then dominated by the integrable function $\log(1+\bar f)$, and the
extended log expectation is at most $\int\log^+f\,d\mu\le\int\log(1+\bar f)\,d\mu\le R$, since
the integral of $\log^-f$ is nonnegative.

## References

* [OpenAI, *openai/math*, revision 3344da59
  (lean/OAI/Probability/GaussianReplacement/ActualRow.lean, lines 272–304)][openai2026math3344da59]
* [OpenAI, *Replacing Gaussian observations in memory-constrained inference*
  (proof of Proposition 3.2, p. 13)][openai2026replacinggaussian]
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability

/-- **Consequences of a logarithmic integral bound.** Let $A$ be a measurable space, let $\mu$ be a
measure on $A$, and let $f\colon A\to[0,\infty]$ be a measurable function. For $x\in[0,\infty]$,
let $\bar x$ be the real number $x$ if $x<\infty$, and let $\bar\infty=0$. With $\log$ the natural
logarithm and $\log 0=0$, let $\log^+x=\max(\log\bar x,0)$, a real number, and let
$\log^-x\in[0,\infty]$ be $+\infty$ if $x=0$ and $\max(-\log\bar x,0)$ if $x>0$. Write $\bar f$,
$\log^+f$ and $\log^-f$ for the functions $a\mapsto\overline{f(a)}$, $a\mapsto\log^+f(a)$ and
$a\mapsto\log^-f(a)$ on $A$. The extended log expectation of $f$ is
$$\mathbb E_\mu[\log f]=\int\log^+f\,d\mu-\int\log^-f\,d\mu\in[-\infty,\infty],$$
where both integrals take values in $[0,\infty]$ and their difference is taken in the extended
real numbers, with $\infty-\infty=-\infty$. Let $R\ge0$ be a real number such that the integral
of the nonnegative function $\log(1+\bar f)$, taken in $[0,\infty]$, is at most $R$. Then
$\log(1+\bar f)$ is $\mu$-integrable, its integral, a real number, is at most $R$, the function
$\log^+f$ is $\mu$-integrable, and $\mathbb E_\mu[\log f]\le R$.

Sources:
- [OpenAI, *openai/math*, revision 3344da59 (the Lean formalization accompanying the preprint
  *Replacing Gaussian observations in memory-constrained inference*: the proof in
  lean/OAI/Probability/GaussianReplacement/ActualRow.lean, lines 278–304, with the bound of
  lines 272–276; the definitions of $\log^+$, $\log^-$ and the extended log expectation in
  lean/ComparatorChallenges/GaussianReplacement.lean, lines 133–140)][openai2026math3344da59]
- [OpenAI, *Replacing Gaussian observations in memory-constrained inference* (preprint dated
  27 September 2026, file at revision 3344da59 of openai/math, proof of Proposition 3.2,
  p. 13, which draws these conclusions for one particular density
  function)][openai2026replacinggaussian] -/
public theorem log_integral_bound_consequences {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : ∫⁻ a, ENNReal.ofReal (Real.log (1 + (f a).toReal)) ∂μ ≤ ENNReal.ofReal R) :
    Integrable (fun a ↦ Real.log (1 + (f a).toReal)) μ ∧
      ∫ a, Real.log (1 + (f a).toReal) ∂μ ≤ R ∧
      Integrable (fun a ↦ Real.posLog (f a).toReal) μ ∧
      ((∫⁻ a, ENNReal.ofReal (Real.posLog (f a).toReal) ∂μ : ℝ≥0∞) : EReal) -
          ((∫⁻ a, (if f a = 0 then ∞ else ENNReal.ofReal (max (-Real.log (f a).toReal) 0)) ∂μ :
            ℝ≥0∞) : EReal) ≤ (R : EReal) := by
  -- For every `x : ℝ≥0∞`, `0 ≤ log (1 + x̄)` and `log⁺ x̄ ≤ log (1 + x̄)`.
  have hg0 (a : A) : 0 ≤ Real.log (1 + (f a).toReal) :=
    Real.log_nonneg (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hpos (a : A) : Real.posLog (f a).toReal ≤ Real.log (1 + (f a).toReal) :=
    Real.posLog_le_log_one_add ENNReal.toReal_nonneg
  have hgm : Measurable fun a ↦ Real.log (1 + (f a).toReal) :=
    (measurable_const.add hf.ennreal_toReal).log
  have hint : Integrable (fun a ↦ Real.log (1 + (f a).toReal)) μ :=
    ⟨hgm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg0)).2 (hR.trans_lt ENNReal.ofReal_lt_top)⟩
  have hposR : ∫⁻ a, ENNReal.ofReal (Real.posLog (f a).toReal) ∂μ ≤ ENNReal.ofReal R :=
    (lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal (hpos a)).trans hR
  refine ⟨hint, ?_, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hR0 hR
  · refine hint.mono'
      (Real.continuous_posLog.measurable.comp hf.ennreal_toReal).aestronglyMeasurable
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
    exact hpos a
  · calc _ ≤ ((ENNReal.ofReal R : ℝ≥0∞) : EReal) - 0 :=
          EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hposR)
            (EReal.coe_ennreal_nonneg _)
      _ = (R : EReal) := by rw [sub_zero, EReal.coe_ennreal_ofReal, max_eq_left hR0]

end WantedExt.Probability
