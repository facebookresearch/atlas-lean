/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Omnipredictors

Omniprediction with a supplied loss post-processing, and the Bayes omnipredictor guarantee.

This module defines `bernoulliLoss` (the expected loss of an action under a binary
forecast) and `IsOmnipredictor` (an omnipredictor with a supplied post-processing map),
and proves `bayes_isOmnipredictor`: a Bayes forecast, post-processed by action maps that
are `η`-optimal under every Bernoulli forecast, is an `η`-omnipredictor for every loss in
the family (under measurability and integrability hypotheses).

`IsDecisionOmnipredictor` additionally requires the rule to be near-optimal under each
Bernoulli forecast. `isDecisionOmnipredictor_iff` characterizes both comparisons without
infima, and `IsDecisionOmnipredictor.exists_postprocessing` gives a witness for each loss.

Sources: P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*,
ITCS 2022, arXiv:2109.05389, Definition 4.1 and Lemma 4.2; P. Gopalan, L. Hu, M. P. Kim,
O. Reingold and U. Wieder, *Loss Minimization through the Lens of Outcome
Indistinguishability*, ITCS 2023, arXiv:2210.08649, Definition 3.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExt.MachineLearning.Omnipredictors

/-- Expected loss of action `t` under a binary forecast `v`; `true` is label one.
Source: Gopalan et al., *Omnipredictors* (ITCS 2022), Definition 4.1. -/
noncomputable def bernoulliLoss (ℓ : ℝ → Bool → ℝ) (v : unitInterval) (t : ℝ) : ℝ :=
  ∫ y, ℓ t y ∂bernoulliMeasure true false v

/-- **Omnipredictor with a supplied post-processing.** For a supplied action map `k`, the
predictor `p` is an `ε`-omnipredictor for the losses `L` against the comparators `C` when
`ε ≥ 0` and, for every loss `ℓ ∈ L`, the losses of the selected actions `k ℓ ∘ p` and of every
comparator are integrable and the risk of `k ℓ ∘ p` is at most the extended-real infimum of the
comparator risks plus `ε`. The action map is an argument, not chosen here; no optimal
comparator, nonempty comparator class, or lower bound on comparator risks is presumed.

Sources: Gopalan et al., *Omnipredictors* (ITCS 2022), §4, Definition 3, which permits any
loss-dependent post-processing. In Gopalan et al., *Loss Minimization through the Lens of
Outcome Indistinguishability* (ITCS 2023), Definition 3.7, `k ℓ` is the Bernoulli-optimal
decision function; here that optimality is the separate hypothesis `hkOptimal` of
`bayes_isOmnipredictor`. -/
noncomputable def IsOmnipredictor {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ℓ ∈ L,
    Integrable (fun z => ℓ (k ℓ (p z.1)) z.2) D ∧
    (∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D) ∧
    (risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) : EReal) ≤
      (⨅ c : C, (risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ) : EReal)) + (ε : EReal)

/-- **Omniprediction with Bernoulli-optimal decisions.** Let `D` be a probability law on
features in a measurable space `X` and binary labels. Fix a predictor `p : X → [0,1]`, a
family `L` of real-valued losses on real actions and binary labels, a class `C` of functions
from `X` to the reals, and an action rule `k` depending only on the loss and forecast.
The errors `ε` and `η` must be nonnegative, even if `L` is empty. For each `ℓ ∈ L`:

* At every forecast `v`, the expected loss of `k ℓ v` under a Bernoulli label of mean `v`
  is within `η` of the infimum over all real actions. Thus `η = 0` requires an exact
  minimizer, with arbitrary tie breaking. Any restriction of the actions counts against `η`.
* Under `D`, the loss of `k ℓ ∘ p` and the loss of each real-valued comparator in `C` are
  integrable. The risk of `k ℓ ∘ p` is at most the infimum of the comparator risks plus
  `ε + η`. Both infima use extended reals; the empty comparator class has infimum `+∞`.

Sources: The exact decision rule and risk comparison are from [P. Gopalan, L. Hu, M. P. Kim,
O. Reingold and U. Wieder, *Loss Minimization Through the Lens Of Outcome Indistinguishability*
(ITCS 2023, pp. 60:13 and 60:15, Definition 7)][gopalan2023loss];
[arXiv:2210.08649v2 (pp. 13 and 15, Definition 3.7)][gopalan2022loss].
[P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*
(ITCS 2022, Definition 3, Lemma 4 and §6.1)][gopalan2022omnipredictors];
[arXiv:2109.05389v1 (Definition 4.1 and Lemma 4.2)][gopalan2021omnipredictors]
allow any witnessing post-processing and use Bernoulli minimization for the Bayes rule.
The explicit slack relative to all real actions, integrability and extended-real infima
are conventions of this formulation. -/
noncomputable def IsDecisionOmnipredictor {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (ε η : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ η ∧
    (∀ ℓ ∈ L, ∀ v : unitInterval, (bernoulliLoss ℓ v (k ℓ v) : EReal) ≤
      (⨅ t : ℝ, (bernoulliLoss ℓ v t : EReal)) + (η : EReal)) ∧
    IsOmnipredictor D p L C k (ε + η)

/-- **Pointwise comparisons for decision omniprediction.** For a probability law on features
and binary labels, a predictor and a fixed loss-dependent action rule satisfy decision
omniprediction exactly when both errors are nonnegative and the following hold for each
loss in the family. At each forecast the chosen action competes with every real action
under that Bernoulli law up to `η`. The chosen and comparator losses are integrable under
the data law, and the post-processed predictor competes with every comparator up to `ε + η`.
No best comparator or best action is assumed to exist.

Source: The comparison with each hypothesis follows [P. Gopalan, L. Hu, M. P. Kim,
O. Reingold and U. Wieder, *Loss Minimization Through the Lens Of Outcome Indistinguishability*
(ITCS 2023, Definition 7)][gopalan2023loss]. The equivalence with the two extended-real
infima, including the slack, is derived here. -/
theorem isDecisionOmnipredictor_iff {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (ε η : ℝ) :
    IsDecisionOmnipredictor D p L C k ε η ↔
      0 ≤ ε ∧ 0 ≤ η ∧
      (∀ ℓ ∈ L, ∀ v : unitInterval, ∀ t : ℝ,
        bernoulliLoss ℓ v (k ℓ v) ≤ bernoulliLoss ℓ v t + η) ∧
      ∀ ℓ ∈ L, Integrable (fun z => ℓ (k ℓ (p z.1)) z.2) D ∧
        (∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D) ∧
        ∀ c ∈ C, risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) ≤
          risk (fun a z => ℓ (a z.1) z.2) D c + (ε + η) := by
  have shift (a b : ℝ) (s : EReal) : (a : EReal) ≤ s + (b : EReal) ↔ ((a - b : ℝ) : EReal) ≤ s := by
    rw [EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b))
      (.inl (EReal.coe_ne_top b))]
  simp only [IsDecisionOmnipredictor, IsOmnipredictor, shift, le_iInf_iff, Subtype.forall,
    EReal.coe_le_coe_iff, sub_le_iff_le_add]
  exact ⟨fun ⟨he, hn, hk, _, h⟩ => ⟨he, hn, hk, h⟩,
    fun ⟨he, hn, hk, h⟩ => ⟨he, hn, hk, add_nonneg he hn, h⟩⟩

/-- **Existence of a post-processing for each loss.** Suppose a predictor on a measurable
feature space satisfies decision omniprediction for a probability law on features and binary
labels, with risk error `ε` and Bernoulli decision slack `η`. For each loss in the family
there is a function of the forecast alone whose risk is at most that of every comparator
plus `ε + η`. Its loss and each comparator loss are integrable.

Source: [P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*
(ITCS 2022, Definition 3)][gopalan2022omnipredictors] asks for a post-processing for each
loss. The implication is derived here, comparing to each comparator rather than assuming
that a minimum is attained. -/
theorem IsDecisionOmnipredictor.exists_postprocessing {X : Type*} [MeasurableSpace X]
    {D : Measure (X × Bool)} [IsProbabilityMeasure D] {p : X → unitInterval}
    {L : Set (ℝ → Bool → ℝ)} {C : Set (X → ℝ)}
    {k : (ℝ → Bool → ℝ) → unitInterval → ℝ} {ε η : ℝ}
    (h : IsDecisionOmnipredictor D p L C k ε η) (ℓ : ℝ → Bool → ℝ) (hℓ : ℓ ∈ L) :
    ∃ g : unitInterval → ℝ, Integrable (fun z => ℓ (g (p z.1)) z.2) D ∧
      ∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D ∧
        risk (fun a z => ℓ (a z.1) z.2) D (fun x => g (p x)) ≤
          risk (fun a z => ℓ (a z.1) z.2) D c + (ε + η) := by
  obtain ⟨hi, hc, hr⟩ := ((isDecisionOmnipredictor_iff ..).mp h).2.2.2 ℓ hℓ
  exact ⟨k ℓ, hi, fun c hmem => ⟨hc c hmem, hr c hmem⟩⟩

/-- Bernoulli loss as an explicit mixture over the two labels: the integral against
`bernoulliMeasure true false v` is `v * ℓ t true + (1 - v) * ℓ t false`
(`ProbabilityTheory.integral_bernoulliMeasure`). -/
private theorem bernoulliLoss_eq (ℓ : ℝ → Bool → ℝ) (v : unitInterval) (t : ℝ) :
    bernoulliLoss ℓ v t = (v : ℝ) * ℓ t true + (1 - (v : ℝ)) * ℓ t false := by
  unfold bernoulliLoss
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]

/-- Risk as expected Bernoulli loss under the Bayes forecast. For a measurable action
function `a` (`ha`) with measurable loss sections (`hℓ`), if the forecast `p` is Bayes
(`hpBayes`: the conditional label mean given the features equals `p` a.e.) and the loss
is integrable (`he`), then the Bernoulli-loss field is integrable and the risk equals its
integral. Proof: split the loss into the `y = true` and `y = false` parts (each an
indicator-weighted integrable piece of `he`), pull the feature-measurable loss sections
out of the feature-conditional expectation
(`MeasureTheory.condExp_mul_of_aestronglyMeasurable_left`), rewrite the conditional label
mean and its complement with `hpBayes`, and take integrals (`integral_condExp`). -/
private theorem integral_loss_eq {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (p : X → unitInterval) (ℓ : ℝ → Bool → ℝ) (a : X → ℝ)
    (ha : Measurable a) (hℓ : ∀ y, Measurable (fun t => ℓ t y))
    (hpBayes : ∀ᵐ z ∂D, condExp (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) D
        (fun z => if z.2 then (1 : ℝ) else 0) z = (p z.1 : ℝ))
    (he : Integrable (fun z => ℓ (a z.1) z.2) D) :
    Integrable (fun z => bernoulliLoss ℓ (p z.1) (a z.1)) D ∧
      (∫ z, ℓ (a z.1) z.2 ∂D) = ∫ z, bernoulliLoss ℓ (p z.1) (a z.1) ∂D := by
  set Y : (X × Bool) → ℝ := fun z => if z.2 then (1 : ℝ) else 0 with hY_def
  have hm : MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance
      ≤ (inferInstance : MeasurableSpace (X × Bool)) :=
    measurable_fst.comap_le
  have hS : MeasurableSet {z : X × Bool | z.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hYeq : Y = {z : X × Bool | z.2 = true}.indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z.2 = true
    · rw [Set.indicator_of_mem hz]
      simp [hY_def, hz]
    · rw [Set.indicator_of_notMem hz]
      simp [hY_def, hz]
  have hY : Integrable Y D := by
    rw [hYeq]
    exact (integrable_const 1).indicator hS
  have hu : Integrable ((fun z : X × Bool => ℓ (a z.1) true) * Y) D := by
    have hueq : ((fun z : X × Bool => ℓ (a z.1) true) * Y)
        = {z : X × Bool | z.2 = true}.indicator (fun z => ℓ (a z.1) z.2) := by
      funext z
      simp only [Pi.mul_apply]
      by_cases hz : z.2 = true
      · rw [Set.indicator_of_mem hz]
        simp [hY_def, hz]
      · rw [Set.indicator_of_notMem hz]
        simp [hY_def, hz]
    rw [hueq]
    exact he.indicator hS
  have hw : Integrable ((fun z : X × Bool => ℓ (a z.1) false)
      * ((fun _ : X × Bool => (1 : ℝ)) - Y)) D := by
    have hweq : ((fun z : X × Bool => ℓ (a z.1) false)
          * ((fun _ : X × Bool => (1 : ℝ)) - Y))
        = {z : X × Bool | z.2 = true}ᶜ.indicator (fun z => ℓ (a z.1) z.2) := by
      funext z
      simp only [Pi.mul_apply, Pi.sub_apply]
      by_cases hz : z.2 = true
      · have hmem : z ∉ {z : X × Bool | z.2 = true}ᶜ := by simp [hz]
        rw [Set.indicator_of_notMem hmem]
        simp [hY_def, hz]
      · have hmem : z ∈ {z : X × Bool | z.2 = true}ᶜ := by simp [hz]
        rw [Set.indicator_of_mem hmem]
        simp [hY_def, hz]
    rw [hweq]
    exact he.indicator hS.compl
  have hgT : Measurable (fun x : X => ℓ (a x) true) := (hℓ true).comp ha
  have hgF : Measurable (fun x : X => ℓ (a x) false) := (hℓ false).comp ha
  have hfst : @Measurable (X × Bool) X
      (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) _ Prod.fst :=
    comap_measurable _
  have hfT : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : X × Bool → X)
      inferInstance] (fun z : X × Bool => ℓ (a z.1) true) D :=
    ((hgT.comp hfst).stronglyMeasurable).aestronglyMeasurable
  have hfF : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : X × Bool → X)
      inferInstance] (fun z : X × Bool => ℓ (a z.1) false) D :=
    ((hgF.comp hfst).stronglyMeasurable).aestronglyMeasurable
  have h1Y : Integrable ((fun _ : X × Bool => (1 : ℝ)) - Y) D :=
    (integrable_const 1).sub hY
  have hT := condExp_mul_of_aestronglyMeasurable_left
    (m := MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) (μ := D)
    (f := fun z : X × Bool => ℓ (a z.1) true) (g := Y) hfT hu hY
  have hF := condExp_mul_of_aestronglyMeasurable_left
    (m := MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) (μ := D)
    (f := fun z : X × Bool => ℓ (a z.1) false)
    (g := (fun _ : X × Bool => (1 : ℝ)) - Y) hfF hw h1Y
  have hsub := condExp_sub (f := fun _ : X × Bool => (1 : ℝ)) (g := Y)
    (μ := D) (integrable_const 1) hY
    (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance)
  rw [condExp_const hm (1 : ℝ)] at hsub
  have hew : (fun z => ℓ (a z.1) z.2)
      = ((fun z : X × Bool => ℓ (a z.1) true) * Y)
        + ((fun z : X × Bool => ℓ (a z.1) false)
          * ((fun _ : X × Bool => (1 : ℝ)) - Y)) := by
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    by_cases hz : z.2 = true
    · simp [hY_def, hz]
    · simp [hY_def, hz]
  have hadd := condExp_add (μ := D) hu hw
    (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance)
  have hcongr := condExp_congr_ae (μ := D)
    (m := MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance)
    (Filter.Eventually.of_forall fun z => congrFun hew z)
  have hmain : condExp (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) D
      (fun z => ℓ (a z.1) z.2) =ᵐ[D] fun z => bernoulliLoss ℓ (p z.1) (a z.1) := by
    filter_upwards [hcongr, hadd, hT, hF, hsub, hpBayes] with z he1 he2 he3 he4 he5 he6
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at he2 he3 he4 he5
    rw [bernoulliLoss_eq]
    rw [he1, he2, he3, he4, he5, he6]
    ring
  have hint : (∫ z, ℓ (a z.1) z.2 ∂D) = ∫ z, bernoulliLoss ℓ (p z.1) (a z.1) ∂D :=
    (integral_condExp hm).symm.trans (integral_congr_ae hmain)
  exact ⟨integrable_condExp.congr hmain, hint⟩

/-- **Bayes omnipredictor.** A Bayes forecast is simultaneously an omnipredictor for every
loss in `L`, with error `η` when each data-independent action map `k ℓ` is `η`-optimal under
every Bernoulli forecast. With `η = 0`, the action maps are exact minimizers and the error is
zero. The predictor is shared across the loss family; the loss can be chosen after learning.

The action infimum ranges over all real actions. An interval-restricted action is allowed
only if its loss is within `η` of this unrestricted infimum, including the restriction cost.
Neither action nor comparator infima need be attained, and minimizer ties are unrestricted.

This is the measurable, integrable formulation: the forecast, action maps, comparator
functions and loss sections are measurable, and every risk in the guarantee is integrable.
The Bayes condition is equality almost everywhere with the conditional expectation of the
zero-one label given the feature sigma-algebra. Infima are taken in `EReal` to handle empty
or unbounded-below classes without the default-value convention for real infima.

Sources: P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*,
ITCS 2022, arXiv:2109.05389, Definition 4.1 and Lemma 4.2; P. Gopalan, L. Hu, M. P. Kim,
O. Reingold and U. Wieder, *Loss Minimization through the Lens of Outcome
Indistinguishability*, ITCS 2023, arXiv:2210.08649, Definition 3.7. -/
public theorem bayes_isOmnipredictor {X : Type*} [MeasurableSpace X]
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (p : X → unitInterval)
    (L : Set (ℝ → Bool → ℝ)) (C : Set (X → ℝ))
    (k : (ℝ → Bool → ℝ) → unitInterval → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hp : Measurable p) (hk : ∀ ℓ ∈ L, Measurable (k ℓ))
    (hc : ∀ c ∈ C, Measurable c) (hℓ : ∀ ℓ ∈ L, ∀ y, Measurable (fun t => ℓ t y))
    (hpBayes : ∀ᵐ z ∂D,
      condExp (MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance) D
        (fun z => if z.2 then (1 : ℝ) else 0) z = (p z.1 : ℝ))
    (hkOptimal : ∀ ℓ ∈ L, ∀ v : unitInterval,
      (bernoulliLoss ℓ v (k ℓ v) : EReal) ≤
        (⨅ t : ℝ, (bernoulliLoss ℓ v t : EReal)) + (η : EReal))
    (hkIntegrable : ∀ ℓ ∈ L, Integrable (fun z => ℓ (k ℓ (p z.1)) z.2) D)
    (hcIntegrable : ∀ ℓ ∈ L, ∀ c ∈ C, Integrable (fun z => ℓ (c z.1) z.2) D) :
    IsOmnipredictor D p L C k η := by
  unfold IsOmnipredictor
  refine ⟨hη, fun ℓ hℓL => ⟨hkIntegrable ℓ hℓL, fun c hcC => hcIntegrable ℓ hℓL c hcC, ?_⟩⟩
  have hreal : ∀ c : C, risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x))
      ≤ risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ) + η := by
    intro c
    obtain ⟨hb_star, heq_star⟩ := integral_loss_eq D p ℓ (fun x => k ℓ (p x))
      ((hk ℓ hℓL).comp hp) (hℓ ℓ hℓL) hpBayes (hkIntegrable ℓ hℓL)
    obtain ⟨hb_c, heq_c⟩ := integral_loss_eq D p ℓ (c : X → ℝ)
      (hc _ c.2) (hℓ ℓ hℓL) hpBayes (hcIntegrable ℓ hℓL _ c.2)
    have hpt : ∀ z : X × Bool, bernoulliLoss ℓ (p z.1) (k ℓ (p z.1))
        ≤ bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) + η := by
      intro z
      have h1 := hkOptimal ℓ hℓL (p z.1)
      have h2 : (⨅ t : ℝ, (bernoulliLoss ℓ (p z.1) t : EReal))
          ≤ (bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) : EReal) :=
        iInf_le _ _
      have h3 := add_le_add_left h2 (η : EReal)
      have h4 : (bernoulliLoss ℓ (p z.1) (k ℓ (p z.1)) : EReal)
          ≤ ((bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) + η : ℝ) : EReal) := by
        rw [EReal.coe_add]
        exact h1.trans h3
      exact EReal.coe_le_coe_iff.mp h4
    have hmono := integral_mono hb_star (hb_c.add (integrable_const η)) hpt
    have hadd : (∫ z, (bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) + η) ∂D)
        = (∫ z, bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) ∂D) + η := by
      have h := integral_add' hb_c (integrable_const η)
      simp only [integral_const, probReal_univ, one_smul] at h
      exact h
    have rstar : risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x))
        = ∫ z, ℓ (k ℓ (p z.1)) z.2 ∂D := rfl
    have rc : risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ)
        = ∫ z, ℓ ((c : X → ℝ) z.1) z.2 ∂D := rfl
    rw [rstar, rc]
    calc (∫ z, ℓ (k ℓ (p z.1)) z.2 ∂D)
        = ∫ z, bernoulliLoss ℓ (p z.1) (k ℓ (p z.1)) ∂D := heq_star
      _ ≤ (∫ z, bernoulliLoss ℓ (p z.1) ((c : X → ℝ) z.1) ∂D) + η := by
          rw [← hadd]
          exact hmono
      _ = (∫ z, ℓ ((c : X → ℝ) z.1) z.2 ∂D) + η := by rw [heq_c]
  have hle : ((risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) - η : ℝ) : EReal)
      ≤ ⨅ c : C, ((risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ) : ℝ) : EReal) :=
    le_iInf fun c => EReal.coe_le_coe (by linarith [hreal c])
  calc ((risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) : ℝ) : EReal)
      = ((risk (fun a z => ℓ (a z.1) z.2) D (fun x => k ℓ (p x)) - η : ℝ) : EReal)
        + (η : EReal) := by
          rw [← EReal.coe_add, sub_add_cancel]
    _ ≤ (⨅ c : C, ((risk (fun a z => ℓ (a z.1) z.2) D (c : X → ℝ) : ℝ) : EReal))
        + (η : EReal) := add_le_add_left hle _

end CSLibExt.MachineLearning.Omnipredictors

end
