/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! # Decision-curve net benefit

The two positive-cell probabilities give a rule's benefit relative to the treat-none baseline.
We use the positive prevalence and its positive complement only to express the joint masses
in terms of the conditional rates. No assumptions about calibration are needed.
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.DecisionCurveNetBenefitWanted

open MeasureTheory ProbabilityTheory

/-- **Prevalence of a binary outcome.** For a measure $P$ and a binary state $D$, this is the
mass of $\{D=1\}$ converted to a real number by `toReal`, so an infinite mass gives $0$. When
$P$ is a probability law and $D$ is measurable, it is the population prevalence $P(D=1)$.

Source: Vickers and Elkin, [*Decision curve analysis*, Table 1 and Figure 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC2577036/),
for prevalence in the population being evaluated. -/
noncomputable def prevalence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Bool) : ℝ :=
  (P {ω | D ω = true}).toReal

/-- **True-positive rate of a binary decision rule.** For a measure $P$, binary state $D$,
binary decision $\widehat D$ and supplied real denominator $\pi$, this is the mass of
$\{\widehat D=1,D=1\}$, converted to a real number by `toReal` (an infinite mass gives $0$),
divided by $\pi$; for $\pi=0$ the value is $0$. When $P$ is a probability law, $D$ and
$\widehat D$ are measurable and $\pi=P(D=1)>0$, it is the fraction of cases with a positive
decision.

Source: Vickers and Elkin, [*Decision curve analysis*, Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC2577036/),
for the binary prediction-by-outcome table; the ratio here uses population masses. -/
noncomputable def truePositiveRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D Dhat : Ω → Bool) (π : ℝ) : ℝ :=
  (P {ω | Dhat ω = true ∧ D ω = true}).toReal / π

/-- **False-positive rate of a binary decision rule.** For a measure $P$, binary state $D$,
binary decision $\widehat D$ and supplied real parameter $\pi$, this is the mass of
$\{\widehat D=1,D=0\}$, converted to a real number by `toReal` (an infinite mass gives $0$),
divided by $1-\pi$; for $\pi=1$ the value is $0$. When $P$ is a probability law, $D$ and
$\widehat D$ are measurable and $\pi=P(D=1)<1$, it is the fraction of noncases with a positive
decision.

Source: Vickers and Elkin, [*Decision curve analysis*, Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC2577036/),
for the binary prediction-by-outcome table; the ratio here uses population masses. -/
noncomputable def falsePositiveRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D Dhat : Ω → Bool) (π : ℝ) : ℝ :=
  (P {ω | Dhat ω = true ∧ D ω = false}).toReal / (1 - π)

/-- **Vickers–Elkin net benefit.** Let `D` be a measurable binary disease-state random variable
with prevalence `π = P(D = 1) ∈ (0, 1)`, and let `Dhat` be a measurable binary decision rule
(`Dhat = 1` denotes intervention), with sensitivity `TPR = P(Dhat = 1 | D = 1)` and
false-positive rate `FPR = P(Dhat = 1 | D = 0)`. For a threshold probability `pt ∈ (0, 1)`
with harm-to-benefit odds `w(pt) = pt / (1 - pt)`, the net benefit of `Dhat` at `pt` is
`NB(Dhat; pt) = P(Dhat = 1, D = 1) - P(Dhat = 1, D = 0) * (pt / (1 - pt))` with
probabilities read as real numbers, equivalently
`π * TPR - (1 - π) * FPR * (pt / (1 - pt))`, both equalities carried in the subtype below.

Sources: A. J. Vickers and E. B. Elkin, "Decision curve analysis: a novel method for
evaluating prediction models", Medical Decision Making 26(6) (2006), 565–574,
https://doi.org/10.1177/0272989X06295361; A. J. Vickers, B. Van Calster, and
E. W. Steyerberg, "Net benefit approaches to the evaluation of prediction models, molecular
markers, and diagnostic tests", BMJ 352 (2016), i6, https://doi.org/10.1136/bmj.i6. -/
public noncomputable def netBenefit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D Dhat : Ω → Bool) (hD : Measurable D) (hDhat : Measurable Dhat)
    (π : ℝ) (hπ : π = prevalence P D) (hπ01 : π ∈ Set.Ioo 0 1) :
    { f : (pt : ℝ) → pt ∈ Set.Ioo 0 1 → ℝ //
      ∀ (pt : ℝ) (hpt : pt ∈ Set.Ioo 0 1),
        f pt hpt = (P {ω | Dhat ω = true ∧ D ω = true}).toReal
          - (P {ω | Dhat ω = true ∧ D ω = false}).toReal * (pt / (1 - pt))
        ∧ f pt hpt = π * truePositiveRate P D Dhat π
          - (1 - π) * falsePositiveRate P D Dhat π * (pt / (1 - pt)) } := by
  let tp := {ω | Dhat ω = true ∧ D ω = true}
  let fn := {ω | Dhat ω = false ∧ D ω = true}
  let fp := {ω | Dhat ω = true ∧ D ω = false}
  have cases_eq : {ω | D ω = true} = tp ∪ fn := by
    ext ω; cases h : Dhat ω <;> simp [tp, fn, h]
  have disj : Disjoint tp fn := by
    rw [Set.disjoint_left]; rintro ω ⟨h, _⟩ ⟨h', _⟩; simp_all
  have measurable_fn : MeasurableSet fn :=
    (hDhat (measurableSet_singleton false)).inter (hD (measurableSet_singleton true))
  have total : π = P.real tp + P.real fn := by
    rw [hπ]; change P.real {ω | D ω = true} = _
    rw [cases_eq, measureReal_union disj measurable_fn]
  refine ⟨fun pt _ ↦ π - P.real fn - P.real fp * (pt / (1 - pt)), fun pt _ ↦ ?_⟩
  have correct : π - P.real fn = P.real tp := by linarith
  rw [correct, truePositiveRate, falsePositiveRate, mul_div_cancel₀ _ hπ01.1.ne',
    mul_div_cancel₀ _ (sub_pos.mpr hπ01.2).ne']
  exact ⟨rfl, rfl⟩

/-- **Net benefit of treating nobody.** At any threshold probability, a rule that never
intervenes contributes neither true nor false positives, so its net benefit is zero.

Source: Vickers and Elkin, [*Decision curve analysis*, “Application: Decision curve analysis”](https://pmc.ncbi.nlm.nih.gov/articles/PMC2577036/),
comparison with the default strategies following Table 1. -/
def netBenefitTreatNone (_pt : ℝ) : ℝ := 0

/-- **Net benefit of treating everybody.** For real parameters $\pi,t$, the baseline is
$\pi-(1-\pi)t/(1-t)$. For a population of prevalence $\pi$ and threshold probability $0<t<1$,
this is the net benefit of the rule that always intervenes. For the unrestricted real input
$t=1$ the formula gives $\pi$, since division by zero gives $0$.

Source: Vickers and Elkin, [*Decision curve analysis*, “Application: Decision curve analysis”](https://pmc.ncbi.nlm.nih.gov/articles/PMC2577036/),
comparison with the default strategies following Table 1. -/
noncomputable def netBenefitTreatAll (π pt : ℝ) : ℝ :=
  π - (1 - π) * (pt / (1 - pt))

end WantedExt.Probability.Statistics.DecisionCurveNetBenefitWanted
