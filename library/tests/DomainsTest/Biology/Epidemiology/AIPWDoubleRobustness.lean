/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AIPWDoubleRobustness

/-!
# Tests for double robustness of augmented inverse probability weighting

The four equiprobable observations have independent response and outcome coordinates.
Both potential outcomes vary. A second law has three Boolean coordinates, with response
probabilities and conditional outcome means that vary with the covariate. The tests apply
`WantedExt.Biology.AIPWDoubleRobustnessWanted.doubleRobustness` with a correct propensity and
incorrect regressions, and with correct regressions and an incorrect propensity.

The private declarations
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.law`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.square_integrable`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.integral_law` provide the probability space.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.response`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.outcome`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.control` specify the observations.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.mar`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_propensity`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_outcome`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_control` verify the true nuisances.

`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.nonzero_bias` checks the bias identity
when both working nuisances are wrong.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_law`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_square`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_integral` give the second law.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariates` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariates_le` specify its covariate
σ-algebra. `DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_average`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_measurable`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_condexp` compute conditional
expectations. `DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_response`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_outcome`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_propensity`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_mean`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_mar` verify the observations
and hypotheses.

`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.Parameter`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_parameter`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.limit_parameter`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_propensity`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_regression` give the fitted models.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_bounds` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.parameter_limit` establish overlap and
parameter convergence. `DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.score_continuous`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.missing_continuous`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.ate_continuous` establish score continuity.

## Main results

`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.missing_population` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.ate_population` exercise both correctness
alternatives on the four-point law.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.covariate_population` exercises both
alternatives with nonconstant true nuisances. `DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_missing` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_ate` derive fitted empirical
consistency from genuinely moving parameters in `[0, 1]`, continuously parameter-dependent
models, and the corresponding uniform laws of large numbers. The Boolean argument exercises
both correctness alternatives. The population examples use incorrect working nuisances.

Source: H. Bang and J. M. Robins, *Doubly robust estimation in missing data and causal
inference models*, Biometrics 61 (2005), 962–973,
https://doi.org/10.1111/j.1541-0420.2005.00377.x.
-/

namespace DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open MathlibExt.Probability.Causality
open MissingOutcomes
open WantedExt.Biology.AIPWDoubleRobustnessWanted

private noncomputable def law : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, false) + Measure.dirac (true, true))

private instance : IsProbabilityMeasure law := by
  constructor
  unfold law
  rw [smul_apply]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma square_integrable (f : Bool × Bool → ℝ) : MemLp f 2 law := by
  unfold law
  apply MemLp.smul_measure _ (by norm_num)
  apply MemLp.add_measure
  · apply MemLp.add_measure
    · apply MemLp.add_measure <;> exact memLp_dirac (by finiteness)
    · exact memLp_dirac (by finiteness)
  · exact memLp_dirac (by finiteness)

private lemma integral_law (f : Bool × Bool → ℝ) :
    (∫ ω, f ω ∂law) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hi (ω : Bool × Bool) : Integrable f (Measure.dirac ω) :=
    (memLp_dirac (p := 2) (by finiteness)).integrable (by norm_num)
  rw [law, integral_smul_measure]
  rw [integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def response : Set (Bool × Bool) := {ω | ω.1 = true}

private def outcome (ω : Bool × Bool) : ℝ := if ω.2 then 3 else 1

private def control (ω : Bool × Bool) : ℝ := if ω.2 then 2 else 0

private lemma mar (a b : ℝ) (R : Set (Bool × Bool))
    (hR : R = response ∨ R = responseᶜ) :
    ∀ B : Set ℝ, MeasurableSet B →
      law[(R ∩ (fun ω => if ω.2 then a else b) ⁻¹' B).indicator (1 : Bool × Bool → ℝ) | ⊥] =ᵐ[law]
        law[R.indicator (1 : Bool × Bool → ℝ) | ⊥] *
          law[((fun ω => if ω.2 then a else b) ⁻¹' B).indicator (1 : Bool × Bool → ℝ) | ⊥] := by
  intro B _hB
  simp only [condExp_bot, integral_law]
  apply Filter.Eventually.of_forall
  intro ω
  rcases hR with rfl | rfl <;>
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;>
    norm_num [response, ha, hb]

private lemma truth_propensity : law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] =
    fun _ => (1 / 2 : ℝ) := by
  simp [condExp_bot, integral_law, response]
  norm_num

private lemma truth_outcome : law[outcome | ⊥] = fun _ => (2 : ℝ) := by
  simp [condExp_bot, integral_law, outcome]
  norm_num

private lemma truth_control : law[control | ⊥] = fun _ => (1 : ℝ) := by
  simp [condExp_bot, integral_law, control]
  norm_num

private lemma missing_population (π m : ℝ) (hπ : 0 < π)
    (hc : π = 1 / 2 ∨ m = 2) :
    (∫ ω, aipwScore response id (fun _ => π) (fun _ => m) outcome ω ∂law) = 2 := by
  have h := doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete)
    outcome (measurable_of_finite _) (square_integrable _) (mar 3 1 response (Or.inl rfl))
    (1 / 2) (by norm_num) (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)
  have hi := (h.1 (fun _ => π) (fun _ => m) stronglyMeasurable_const
    stronglyMeasurable_const (square_integrable _) π hπ (.of_forall fun _ => le_rfl)).2.2.2.2.2
  have hcorrect : (fun _ : Bool × Bool => π) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      (fun _ : Bool × Bool => m) =ᵐ[law] law[outcome | ⊥] := by
    rw [truth_propensity, truth_outcome]
    exact hc.imp (fun hp => .of_forall fun _ => hp) (fun hm => .of_forall fun _ => hm)
  have hy : (∫ ω, outcome ω ∂law) = 2 := by rw [integral_law]; norm_num [outcome]
  exact (hi hcorrect).trans hy

example : (∫ ω, aipwScore response id (fun _ => 1 / 2) (fun _ => 0) outcome ω ∂law) = 2 :=
  missing_population (1 / 2) 0 (by norm_num) (Or.inl rfl)

example : (∫ ω, aipwScore response id (fun _ => 1 / 4) (fun _ => 2) outcome ω ∂law) = 2 :=
  missing_population (1 / 4) 2 (by norm_num) (Or.inr rfl)

private lemma ate_population (e m₀ m₁ : ℝ) (he : 0 < e) (he₁ : e < 1)
    (hc : e = 1 / 2 ∨ (m₀ = 1 ∧ m₁ = 2)) :
    (∫ ω, aipwATEScore response id (fun _ => e) (fun _ => m₀) (fun _ => m₁)
      (observed response control outcome) ω ∂law) = 1 := by
  have h := doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete)
    outcome (measurable_of_finite _) (square_integrable _) (mar 3 1 response (Or.inl rfl))
    (1 / 2) (by norm_num) (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)
  have hi := h.2.2.1 control (measurable_of_finite _) (square_integrable _)
    (mar 2 0 responseᶜ (Or.inr rfl))
    (by rw [truth_propensity]; exact .of_forall fun _ => by norm_num)
    (fun _ => e) (fun _ => m₀) (fun _ => m₁) stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const (square_integrable _) (square_integrable _) (min e (1 - e))
    (lt_min he (sub_pos.mpr he₁)) (.of_forall fun _ => ⟨min_le_left _ _, min_le_right _ _⟩)
  have hcorrect : (fun _ : Bool × Bool => e) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      ((fun _ : Bool × Bool => m₀) =ᵐ[law] law[control | ⊥] ∧
        (fun _ : Bool × Bool => m₁) =ᵐ[law] law[outcome | ⊥]) := by
    rw [truth_propensity, truth_outcome, truth_control]
    exact hc.imp (fun hp => .of_forall fun _ => hp)
      (fun hm => ⟨.of_forall fun _ => hm.1, .of_forall fun _ => hm.2⟩)
  have hy : (∫ ω, outcome ω - control ω ∂law) = 1 := by
    rw [integral_law]
    norm_num [outcome, control]
  exact (hi.2 hcorrect).trans hy

example : (∫ ω, aipwATEScore response id (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0)
    (observed response control outcome) ω ∂law) = 1 :=
  ate_population (1 / 2) 0 0 (by norm_num) (by norm_num) (Or.inl rfl)

example : (∫ ω, aipwATEScore response id (fun _ => 1 / 4) (fun _ => 1) (fun _ => 2)
    (observed response control outcome) ω ∂law) = 1 :=
  ate_population (1 / 4) 1 2 (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩)

private lemma nonzero_bias :
    (∫ ω, aipwScore response id (fun _ => 1 / 4) (fun _ => 0) outcome ω ∂law) = 4 ∧
    (∫ ω, (law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ω - 1 / 4) *
      (law[outcome | ⊥] ω - 0) / (1 / 4) ∂law) = 2 := by
  have h := (doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete) outcome (measurable_of_finite _) (square_integrable _)
    (mar 3 1 response (Or.inl rfl)) (1 / 2) (by norm_num)
    (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)).1
    (fun _ => 1 / 4) (fun _ => 0) stronglyMeasurable_const stronglyMeasurable_const
    (square_integrable _) (1 / 4) (by norm_num) (.of_forall fun _ => le_rfl)
  have hb : (∫ ω, (law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ω - 1 / 4) *
      (law[outcome | ⊥] ω - 0) / (1 / 4) ∂law) = 2 := by
    rw [truth_propensity, truth_outcome, integral_law]
    norm_num
  have hy : (∫ ω, outcome ω ∂law) = 2 := by rw [integral_law]; norm_num [outcome]
  have hi := h.2.2.2.2.1
  rw [hy, hb] at hi
  exact ⟨by linarith, hb⟩

private noncomputable def covariate_law : Measure (Bool × Bool × Bool) :=
  (16⁻¹ : ℝ≥0∞) • ((3 : ℝ≥0∞) • Measure.dirac (false, false, false) +
    (3 : ℝ≥0∞) • Measure.dirac (false, false, true) + Measure.dirac (false, true, false) +
    Measure.dirac (false, true, true) + Measure.dirac (true, false, false) +
    Measure.dirac (true, false, true) + (3 : ℝ≥0∞) • Measure.dirac (true, true, false) +
    (3 : ℝ≥0∞) • Measure.dirac (true, true, true))

private instance : IsProbabilityMeasure covariate_law := by
  constructor
  unfold covariate_law
  rw [smul_apply]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma covariate_square (f : Bool × Bool × Bool → ℝ) : MemLp f 2 covariate_law :=
  MemLp.of_discrete

private lemma covariate_integral (f : Bool × Bool × Bool → ℝ) :
    (∫ ω, f ω ∂covariate_law) =
      (3 * f (false, false, false) + 3 * f (false, false, true) + f (false, true, false) +
        f (false, true, true) + f (true, false, false) + f (true, false, true) +
        3 * f (true, true, false) + 3 * f (true, true, true)) / 16 := by
  have (ω : Bool × Bool × Bool) : IsFiniteMeasure ((3 : ℝ≥0∞) • Measure.dirac ω) :=
    (Measure.dirac ω).smul_finite (by norm_num)
  rw [covariate_law, integral_smul_measure]
  repeat rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private abbrev covariates : MeasurableSpace (Bool × Bool × Bool) :=
  MeasurableSpace.comap Prod.fst inferInstance

private lemma covariates_le : covariates ≤ (inferInstance : MeasurableSpace (Bool × Bool × Bool)) :=
  (measurable_of_finite Prod.fst).comap_le

private noncomputable def covariate_average (f : Bool × Bool × Bool → ℝ) (ω : Bool × Bool × Bool) : ℝ :=
  if ω.1 then
    (f (true, false, false) + f (true, false, true) + 3 * f (true, true, false) +
      3 * f (true, true, true)) / 8
  else
    (3 * f (false, false, false) + 3 * f (false, false, true) + f (false, true, false) +
      f (false, true, true)) / 8

private lemma covariate_measurable (a b : ℝ) :
    StronglyMeasurable[covariates] (fun ω : Bool × Bool × Bool => if ω.1 then a else b) :=
  ((measurable_of_finite (fun x : Bool => if x then a else b)).comp
    (comap_measurable Prod.fst)).stronglyMeasurable

private lemma covariate_condexp (f : Bool × Bool × Bool → ℝ) :
    covariate_law[f | covariates] =ᵐ[covariate_law] covariate_average f := by
  apply (ae_eq_condExp_of_forall_setIntegral_eq covariates_le
    ((covariate_square f).integrable (by norm_num))
    (fun _ _ _ => ((covariate_square _).integrable (by norm_num)).integrableOn)
    (fun s hs _ => ?_) (covariate_measurable _ _).aestronglyMeasurable).symm
  rcases hs with ⟨t, _ht, rfl⟩
  rw [← integral_indicator (MeasurableSet.of_discrete),
    ← integral_indicator (MeasurableSet.of_discrete), covariate_integral, covariate_integral]
  by_cases hf : false ∈ t <;> by_cases ht : true ∈ t <;>
    simp [hf, ht] <;> ring

private def covariate_response : Set (Bool × Bool × Bool) := {ω | ω.2.1 = true}

private def covariate_outcome (ω : Bool × Bool × Bool) : ℝ :=
  (if ω.1 then 3 else 1) + (if ω.2.2 then 2 else 0)

private lemma covariate_propensity :
    covariate_law[covariate_response.indicator (1 : Bool × Bool × Bool → ℝ) | covariates]
      =ᵐ[covariate_law] fun ω => if ω.1 then 3 / 4 else 1 / 4 := by
  refine (covariate_condexp _).trans (.of_forall fun ω => ?_)
  cases h : ω.1 <;> norm_num [covariate_average, covariate_response, h]

private lemma covariate_mean : covariate_law[covariate_outcome | covariates]
    =ᵐ[covariate_law] fun ω => if ω.1 then 4 else 2 := by
  refine (covariate_condexp _).trans (.of_forall fun ω => ?_)
  cases h : ω.1 <;> norm_num [covariate_average, covariate_outcome, h]

private lemma covariate_mar : ∀ B : Set ℝ, MeasurableSet B →
    covariate_law[(covariate_response ∩ covariate_outcome ⁻¹' B).indicator
      (1 : Bool × Bool × Bool → ℝ) | covariates] =ᵐ[covariate_law]
      covariate_law[covariate_response.indicator (1 : Bool × Bool × Bool → ℝ) | covariates] *
      covariate_law[(covariate_outcome ⁻¹' B).indicator
        (1 : Bool × Bool × Bool → ℝ) | covariates] := by
  intro B _hB
  filter_upwards [covariate_condexp ((covariate_response ∩ covariate_outcome ⁻¹' B).indicator
    (1 : Bool × Bool × Bool → ℝ)), covariate_propensity,
    covariate_condexp ((covariate_outcome ⁻¹' B).indicator (1 : Bool × Bool × Bool → ℝ))]
    with ω h1 h2 h3
  simp only [Pi.mul_apply] at *
  rw [h1, h2, h3]
  cases h : ω.1 <;> by_cases h1 : (1 : ℝ) ∈ B <;> by_cases h3 : (3 : ℝ) ∈ B <;>
    by_cases h5 : (5 : ℝ) ∈ B <;>
    norm_num [covariate_average, covariate_outcome, covariate_response, h, h1, h3, h5]

private lemma covariate_population :
    (∫ ω, aipwScore covariate_response id
      (fun ω => if ω.1 then 3 / 4 else 1 / 4) (fun _ => 0) covariate_outcome ω
      ∂covariate_law) = 3 ∧
    (∫ ω, aipwScore covariate_response id (fun _ => 1 / 2)
      (fun ω => if ω.1 then 4 else 2) covariate_outcome ω ∂covariate_law) = 3 := by
  have hover : ∀ᵐ ω ∂covariate_law, 1 / 4 ≤
      covariate_law[covariate_response.indicator (1 : Bool × Bool × Bool → ℝ) | covariates] ω := by
    filter_upwards [covariate_propensity] with ω hω
    rw [hω]
    cases ω.1 <;> norm_num
  have h := (doubleRobustness.{0, 0, 0, 0, 0} covariate_law covariates covariates_le
    covariate_response (by exact MeasurableSet.of_discrete) covariate_outcome
    (measurable_of_finite _) (covariate_square _) covariate_mar (1 / 4) (by norm_num) hover).1
  have hy : (∫ ω, covariate_outcome ω ∂covariate_law) = 3 := by
    rw [covariate_integral]
    norm_num [covariate_outcome]
  constructor
  · have hi := h (fun ω => if ω.1 then 3 / 4 else 1 / 4) (fun _ => 0)
      (covariate_measurable _ _) stronglyMeasurable_const (covariate_square _)
      (1 / 4) (by norm_num) (.of_forall fun ω => by cases ω.1 <;> norm_num)
    exact (hi.2.2.2.2.2 (Or.inl covariate_propensity.symm)).trans hy
  · have hi := h (fun _ => 1 / 2) (fun ω => if ω.1 then 4 else 2)
      stronglyMeasurable_const (covariate_measurable _ _) (covariate_square _)
      (1 / 2) (by norm_num) (.of_forall fun _ => le_rfl)
    exact (hi.2.2.2.2.2 (Or.inr covariate_mean.symm)).trans hy

private abbrev Parameter := Set.Icc (0 : ℝ) 1

private noncomputable def fitted_parameter (n : ℕ) : Parameter :=
  ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith⟩

private def limit_parameter : Parameter := ⟨0, by norm_num⟩

private noncomputable def fitted_propensity (b : Bool) (θ : Parameter) : ℝ :=
  (if b then 1 / 2 else 1 / 4) + θ.val / 4

private def fitted_regression (b : Bool) (c : ℝ) (θ : Parameter) : ℝ :=
  (if b then 0 else c) + θ.val

private lemma fitted_bounds (b : Bool) (θ : Parameter) :
    1 / 4 ≤ fitted_propensity b θ ∧ 1 / 4 ≤ 1 - fitted_propensity b θ := by
  obtain ⟨h0, h1⟩ := θ.property
  cases b <;> simp only [fitted_propensity, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

private lemma parameter_limit {S : Type} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] :
    TendstoInMeasure ν (fun n (_ : S) => fitted_parameter n) atTop
      (fun _ => limit_parameter) := by
  apply tendstoInMeasure_of_tendsto_ae
  · exact fun _ => stronglyMeasurable_const.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro s
    apply tendsto_subtype_rng.mpr
    exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma score_continuous (R : Set (Bool × Bool)) (Y : Bool × Bool → ℝ)
    (π m : Parameter → ℝ) (hπ : Continuous π) (hm : Continuous m)
    (hn : ∀ θ, π θ ≠ 0) (ω : Bool × Bool) :
    Continuous (fun θ => aipwScore R id (fun _ => π θ) (fun _ => m θ) Y ω) := by
  by_cases hr : ω ∈ R
  · simp only [aipwScore, Set.indicator_of_mem hr]
    exact hm.add ((continuous_const.sub hm).div hπ hn)
  · simp only [aipwScore, Set.indicator_of_notMem hr, add_zero]
    exact hm

private lemma missing_continuous (b : Bool) : Continuous
    (fun θ : Parameter => ∫ ω, aipwScore response id
      (fun _ => fitted_propensity b θ) (fun _ => fitted_regression b 2 θ) outcome ω ∂law) := by
  have hp : Continuous (fitted_propensity b) :=
    continuous_const.add (continuous_subtype_val.div_const 4)
  have hm : Continuous (fitted_regression b 2) := continuous_const.add continuous_subtype_val
  have hn : ∀ θ, fitted_propensity b θ ≠ 0 :=
    fun θ => (lt_of_lt_of_le (by norm_num) (fitted_bounds b θ).1).ne'
  have hs := score_continuous response outcome (fitted_propensity b) (fitted_regression b 2)
    hp hm hn
  simp only [integral_law]
  exact ((((hs _).add (hs _)).add (hs _)).add (hs _)).div_const 4

private lemma ate_continuous (b : Bool) : Continuous
    (fun θ : Parameter => ∫ ω, aipwATEScore response id (fun _ => fitted_propensity b θ)
      (fun _ => fitted_regression b 1 θ) (fun _ => fitted_regression b 2 θ)
      (observed response control outcome) ω ∂law) := by
  have hp : Continuous (fitted_propensity b) :=
    continuous_const.add (continuous_subtype_val.div_const 4)
  have hm0 : Continuous (fitted_regression b 1) := continuous_const.add continuous_subtype_val
  have hm1 : Continuous (fitted_regression b 2) := continuous_const.add continuous_subtype_val
  have hn : ∀ θ, fitted_propensity b θ ≠ 0 :=
    fun θ => (lt_of_lt_of_le (by norm_num) (fitted_bounds b θ).1).ne'
  have hc : ∀ θ, 1 - fitted_propensity b θ ≠ 0 :=
    fun θ => (lt_of_lt_of_le (by norm_num) (fitted_bounds b θ).2).ne'
  have hs (ω : Bool × Bool) : Continuous (fun θ => aipwATEScore response id
      (fun _ => fitted_propensity b θ) (fun _ => fitted_regression b 1 θ)
      (fun _ => fitted_regression b 2 θ) (observed response control outcome) ω) :=
    (score_continuous response _ _ _ hp hm1 hn ω).sub
      (score_continuous responseᶜ _ _ _ (continuous_const.sub hp) hm0 hc ω)
  simp only [integral_law]
  exact ((((hs _).add (hs _)).add (hs _)).add (hs _)).div_const 4

private lemma fitted_missing (b : Bool) {S : Type} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (W : ℕ → S → Bool × Bool)
    (hW : iIndepFun W ν) (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | ∃ θ : Parameter, η ≤
        |empiricalAIPW response outcome (fun _ => fitted_propensity b θ)
          (fun _ => fitted_regression b 2 θ) W n s -
          ∫ ω, aipwScore response id (fun _ => fitted_propensity b θ)
            (fun _ => fitted_regression b 2 θ) outcome ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPW response outcome (fun _ => fitted_propensity b (fitted_parameter n))
        (fun _ => fitted_regression b 2 (fitted_parameter n)) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPW response outcome (fun _ => fitted_propensity b (fitted_parameter n))
        (fun _ => fitted_regression b 2 (fitted_parameter n)) W n s) atTop (fun _ => (2 : ℝ)) := by
  have h := (doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete) outcome (measurable_of_finite _) (square_integrable _)
    (mar 3 1 response (Or.inl rfl)) (1 / 2) (by norm_num)
    (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)).2.1 (S := S) (Θ := Parameter)
  have hcorrect : (fun _ : Bool × Bool => fitted_propensity b limit_parameter) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      (fun _ : Bool × Bool => fitted_regression b 2 limit_parameter) =ᵐ[law] law[outcome | ⊥] := by
    rw [truth_propensity, truth_outcome]
    cases b
    · exact Or.inr (.of_forall fun _ => by norm_num [fitted_regression, limit_parameter])
    · exact Or.inl (.of_forall fun _ => by norm_num [fitted_propensity, limit_parameter])
  have hconv := h ν W hW hLaw (fun θ _ => fitted_propensity b θ)
    (fun θ _ => fitted_regression b 2 θ)
    (fun θ => ⟨stronglyMeasurable_const, stronglyMeasurable_const, square_integrable _,
      1 / 4, by norm_num, .of_forall fun _ => (fitted_bounds b θ).1⟩)
    (fun n _ => fitted_parameter n) limit_parameter (fun _ => measurable_const.aemeasurable)
    (parameter_limit ν) hcorrect (1 / 4) (by norm_num)
    (fun n => .of_forall fun _ => .of_forall fun _ => (fitted_bounds b (fitted_parameter n)).1)
    (missing_continuous b).continuousAt hULLN hEstimator
  have hy : (∫ ω, outcome ω ∂law) = 2 := by rw [integral_law]; norm_num [outcome]
  simpa only [hy] using hconv

private lemma fitted_ate (b : Bool) {S : Type} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (W : ℕ → S → Bool × Bool)
    (hW : iIndepFun W ν) (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | ∃ θ : Parameter, η ≤
        |empiricalAIPWATE response control outcome (fun _ => fitted_propensity b θ)
          (fun _ => fitted_regression b 1 θ) (fun _ => fitted_regression b 2 θ) W n s -
          ∫ ω, aipwATEScore response id (fun _ => fitted_propensity b θ)
            (fun _ => fitted_regression b 1 θ) (fun _ => fitted_regression b 2 θ)
            (observed response control outcome) ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPWATE response control outcome
        (fun _ => fitted_propensity b (fitted_parameter n))
        (fun _ => fitted_regression b 1 (fitted_parameter n))
        (fun _ => fitted_regression b 2 (fitted_parameter n)) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPWATE response control outcome
        (fun _ => fitted_propensity b (fitted_parameter n))
        (fun _ => fitted_regression b 1 (fitted_parameter n))
        (fun _ => fitted_regression b 2 (fitted_parameter n)) W n s) atTop (fun _ => (1 : ℝ)) := by
  have h := (doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete) outcome (measurable_of_finite _) (square_integrable _)
    (mar 3 1 response (Or.inl rfl)) (1 / 2) (by norm_num)
    (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)).2.2.2
    control (measurable_of_finite _) (square_integrable _) (mar 2 0 responseᶜ (Or.inr rfl))
    (by rw [truth_propensity]; exact .of_forall fun _ => by norm_num) (S := S) (Θ := Parameter)
  have hcorrect : (fun _ : Bool × Bool => fitted_propensity b limit_parameter) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      ((fun _ : Bool × Bool => fitted_regression b 1 limit_parameter) =ᵐ[law] law[control | ⊥] ∧
        (fun _ : Bool × Bool => fitted_regression b 2 limit_parameter) =ᵐ[law] law[outcome | ⊥]) := by
    rw [truth_propensity, truth_outcome, truth_control]
    cases b
    · exact Or.inr ⟨.of_forall fun _ => by norm_num [fitted_regression, limit_parameter],
        .of_forall fun _ => by norm_num [fitted_regression, limit_parameter]⟩
    · exact Or.inl (.of_forall fun _ => by norm_num [fitted_propensity, limit_parameter])
  have hconv := h ν W hW hLaw (fun θ _ => fitted_propensity b θ)
    (fun θ _ => fitted_regression b 1 θ) (fun θ _ => fitted_regression b 2 θ)
    (fun θ => ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      square_integrable _, square_integrable _, 1 / 4, by norm_num,
      .of_forall fun _ => fitted_bounds b θ⟩)
    (fun n _ => fitted_parameter n) limit_parameter (fun _ => measurable_const.aemeasurable)
    (parameter_limit ν) hcorrect (1 / 4) (by norm_num)
    (fun n => .of_forall fun _ => .of_forall fun _ => fitted_bounds b (fitted_parameter n))
    (ate_continuous b).continuousAt hULLN hEstimator
  have hy : (∫ ω, outcome ω - control ω ∂law) = 1 := by
    rw [integral_law]
    norm_num [outcome, control]
  simpa only [hy] using hconv

end DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness
