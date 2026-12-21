/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PropensityScore
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for propensity scores

A Boolean population checks propensity and finest-score balancing, both directions of
factorization for a reversed-covariate score, and failure of balancing for a constant score.
A second population has four equally weighted covariate strata, two with propensity `1/4`
and two with propensity `3/4`. Independent fair noise makes both potential responses random
conditional on the covariates. The propensity score pools distinct covariate strata. Tests
apply strong ignorability to this coarse score and check overlap, integrability, and conditional
identification. Direct conditional-law calculations give treatment-group means `5/2` and `1`
on the pooled `1/4` stratum, and `9/2` and `1` on the pooled `3/4` stratum. Their differences
`3/2` and `7/2` average to the directly computed average treatment effect `5/2`.
Source: P. R. Rosenbaum and D. B. Rubin, "The Central Role of the Propensity Score in
Observational Studies for Causal Effects", Biometrika 70 (1983), 41–55,
https://doi.org/10.1093/biomet/70.1.41.
-/

public section

namespace DomainsTest.Biology.PropensityScore

open MeasureTheory ProbabilityTheory WantedExt.Biology.PropensityScoreWanted
open scoped MeasureTheory ProbabilityTheory

private noncomputable def covariateLaw : Measure Bool :=
  bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def treatmentLaw : Kernel Bool Bool :=
  Kernel.boolKernel
    (bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩)
    (bernoulliMeasure true false ⟨3 / 4, by constructor <;> norm_num⟩)

private instance : IsProbabilityMeasure covariateLaw := by
  unfold covariateLaw
  infer_instance

private instance : IsMarkovKernel treatmentLaw := by
  unfold treatmentLaw
  infer_instance

private noncomputable def population : Measure (Bool × Bool) :=
  covariateLaw ⊗ₘ treatmentLaw

private instance : IsProbabilityMeasure population := by
  unfold population
  infer_instance

private noncomputable def propensity (x : Bool) : ℝ := if x then 3 / 4 else 1 / 4

private def response1 (ω : Bool × Bool) : ℝ := if ω.1 then 3 else 1

private def response0 (ω : Bool × Bool) : ℝ := if ω.1 then 1 else 0

private lemma propensity_version :
    propensity =ᵐ[population.map Prod.fst]
      treatmentProbability population Prod.snd Prod.fst true := by
  classical
  have hjoint : population.map (fun ω => (ω.1, ω.2)) =
      population.map Prod.fst ⊗ₘ treatmentLaw := by
    have hmap : population.map (fun ω => (ω.1, ω.2)) = population := by
      have hid : (fun ω : Bool × Bool => (ω.1, ω.2)) = id := funext fun _ => rfl
      rw [hid, Measure.map_id]
    rw [hmap]
    change population = population.fst ⊗ₘ treatmentLaw
    rw [show population.fst = covariateLaw from Measure.fst_compProd covariateLaw treatmentLaw]
    rfl
  have hk := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hjoint
  filter_upwards [hk] with x hx
  change propensity x = (condDistrib Prod.snd Prod.fst population x).real {true}
  rw [hx]
  cases x <;> norm_num [propensity, treatmentLaw, Kernel.boolKernel_apply,
    bernoulliMeasure_real_apply]

example :
    (Prod.fst ⟂ᵢ[propensity ∘ Prod.fst,
      (measurable_of_finite propensity).comp measurable_fst; population] Prod.snd) ∧
    (Prod.fst ⟂ᵢ[Prod.fst, measurable_fst; population] Prod.snd) := by
  have h := propensity_score_balancing_strong_ignorability (B := Bool)
    population Prod.fst Prod.snd response1 response0 propensity measurable_fst measurable_snd
    (measurable_of_finite _) (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _) propensity_version
  exact ⟨h.1, h.2.1⟩

example :
    (Prod.fst ⟂ᵢ[Bool.not ∘ Prod.fst,
      (measurable_of_finite Bool.not).comp measurable_fst; population] Prod.snd) ∧
    ∃ f : Bool → ℝ, Measurable f ∧
      propensity ∘ Prod.fst =ᵐ[population] f ∘ (Bool.not ∘ Prod.fst) := by
  have h := propensity_score_balancing_strong_ignorability (B := Bool)
    population Prod.fst Prod.snd response1 response0 propensity measurable_fst measurable_snd
    (measurable_of_finite _) (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _) propensity_version
  have hbal : Prod.fst ⟂ᵢ[Bool.not ∘ Prod.fst,
      (measurable_of_finite Bool.not).comp measurable_fst; population] Prod.snd := by
    apply (h.2.2.1 Bool.not (measurable_of_finite _)).2
    refine ⟨propensity ∘ Bool.not, measurable_of_finite _, Filter.Eventually.of_forall ?_⟩
    intro ω
    simp [Function.comp_def]
  exact ⟨hbal, (h.2.2.1 Bool.not (measurable_of_finite _)).1 hbal⟩

example : ¬ (Prod.fst ⟂ᵢ[(fun _ : Bool => false) ∘ Prod.fst,
    measurable_const.comp measurable_fst; population] Prod.snd) := by
  have h := propensity_score_balancing_strong_ignorability (B := Bool)
    population Prod.fst Prod.snd response1 response0 propensity measurable_fst measurable_snd
    (measurable_of_finite _) (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _) propensity_version
  intro hbal
  obtain ⟨f, _, hfactor⟩ := (h.2.2.1 (fun _ => false) measurable_const).1 hbal
  have hcov : ∀ᵐ x ∂population.map Prod.fst, propensity x = f false :=
    (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (measurable_of_finite propensity) measurable_const)).2 hfactor
  have hmap : population.map Prod.fst = covariateLaw := by
    change population.fst = covariateLaw
    exact Measure.fst_compProd covariateLaw treatmentLaw
  rw [hmap] at hcov
  have hmass (x : Bool) : covariateLaw {x} ≠ 0 := by
    have hp : covariateLaw.real {x} = 1 / 2 := by
      cases x <;> norm_num [covariateLaw, bernoulliMeasure_real_apply]
    intro hz
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hp
    norm_num at hp
  have hfalse := ae_iff_of_countable.mp hcov false (hmass false)
  have htrue := ae_iff_of_countable.mp hcov true (hmass true)
  have heq := hfalse.trans htrue.symm
  norm_num [propensity] at heq

example :
    ((fun ω => (response1 ω, response0 ω)) ⟂ᵢ[propensity ∘ Prod.fst,
      (measurable_of_finite propensity).comp measurable_fst; population] Prod.snd) ∧
    (∀ᵐ s ∂population.map (propensity ∘ Prod.fst),
      0 < treatmentProbability population Prod.snd (propensity ∘ Prod.fst) true s ∧
      treatmentProbability population Prod.snd (propensity ∘ Prod.fst) true s < 1) ∧
    Integrable
      (fun s => treatmentMean population Prod.snd (propensity ∘ Prod.fst) response1 true s -
        treatmentMean population Prod.snd (propensity ∘ Prod.fst) response0 false s)
      (population.map (propensity ∘ Prod.fst)) ∧
    ((fun s => treatmentMean population Prod.snd (propensity ∘ Prod.fst) response1 true s -
      treatmentMean population Prod.snd (propensity ∘ Prod.fst) response0 false s)
      =ᵐ[population.map (propensity ∘ Prod.fst)]
        fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => response1 ω - response0 ω)
          (propensity ∘ Prod.fst) population s) ∧
    (∫ s, treatmentMean population Prod.snd (propensity ∘ Prod.fst) response1 true s -
      treatmentMean population Prod.snd (propensity ∘ Prod.fst) response0 false s
      ∂population.map (propensity ∘ Prod.fst)) = 3 / 2 := by
  have h := propensity_score_balancing_strong_ignorability (B := ℝ)
    population Prod.fst Prod.snd response1 response0 propensity measurable_fst measurable_snd
    (measurable_of_finite _) (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _) propensity_version
  have hi : (fun ω => (response1 ω, response0 ω)) ⟂ᵢ[Prod.fst, measurable_fst; population]
      Prod.snd :=
    h.2.1.comp (measurable_of_finite (fun x : Bool =>
      ((if x then 3 else 1 : ℝ), (if x then 1 else 0 : ℝ)))) measurable_id
  have hov : ∀ x, 0 < propensity x ∧ propensity x < 1 := by
    intro x
    cases x <;> norm_num [propensity]
  have hid := h.2.2.2 hi hov propensity (measurable_of_finite _) h.1
  have hate : (∫ ω, response1 ω - response0 ω ∂population) = 3 / 2 := by
    change (∫ ω, response1 ω - response0 ω ∂covariateLaw ⊗ₘ treatmentLaw) = 3 / 2
    rw [Measure.integral_compProd (Integrable.of_finite)]
    simp only [response1, response0]
    norm_num [covariateLaw, integral_bernoulliMeasure, smul_eq_mul, treatmentLaw,
      Kernel.boolKernel_apply, bernoulliMeasure_real_apply]
  exact ⟨hid.1, hid.2.1, hid.2.2.1, hid.2.2.2.1, hid.2.2.2.2.trans hate⟩

private abbrev CoarseUnit := (Bool × (Bool × Bool)) × Bool

private noncomputable def fullCovariateLaw : Measure (Bool × (Bool × Bool)) :=
  covariateLaw.prod (covariateLaw.prod covariateLaw)

private noncomputable def fullTreatmentLaw : Kernel (Bool × (Bool × Bool)) Bool :=
  treatmentLaw.comap Prod.fst measurable_fst

private instance : IsMarkovKernel fullTreatmentLaw := by
  unfold fullTreatmentLaw
  infer_instance

private noncomputable def coarsePopulation : Measure CoarseUnit :=
  fullCovariateLaw ⊗ₘ fullTreatmentLaw

private instance : IsProbabilityMeasure fullCovariateLaw := by
  unfold fullCovariateLaw
  infer_instance

private instance : IsProbabilityMeasure coarsePopulation := by
  unfold coarsePopulation
  infer_instance

private def coarseCovariate (ω : CoarseUnit) : Bool × Bool := (ω.1.1, ω.1.2.1)

private noncomputable def coarsePropensity (x : Bool × Bool) : ℝ := propensity x.1

private def coarseResponse1 (ω : CoarseUnit) : ℝ :=
  (if ω.1.1 then 3 else 1) + (if ω.1.2.1 then 2 else 0) + (if ω.1.2.2 then 1 else 0)

private def coarseResponse0 (ω : CoarseUnit) : ℝ :=
  (if ω.1.2.1 then 1 else 0) + (if ω.1.2.2 then 1 else 0)

private lemma full_propensity_version :
    (fun x : Bool × (Bool × Bool) => propensity x.1) =ᵐ[coarsePopulation.map Prod.fst]
      treatmentProbability coarsePopulation Prod.snd Prod.fst true := by
  classical
  have hjoint : coarsePopulation.map (fun ω => (ω.1, ω.2)) =
      coarsePopulation.map Prod.fst ⊗ₘ fullTreatmentLaw := by
    have hid : (fun ω : CoarseUnit => (ω.1, ω.2)) = id := funext fun _ => rfl
    rw [hid, Measure.map_id]
    change coarsePopulation = coarsePopulation.fst ⊗ₘ fullTreatmentLaw
    rw [show coarsePopulation.fst = fullCovariateLaw from
      Measure.fst_compProd fullCovariateLaw fullTreatmentLaw]
    rfl
  have hk := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hjoint
  filter_upwards [hk] with x hx
  change propensity x.1 = (condDistrib Prod.snd Prod.fst coarsePopulation x).real {true}
  rw [hx]
  rcases x with ⟨s, a, u⟩
  cases s <;> norm_num [propensity, fullTreatmentLaw, Kernel.comap_apply,
    treatmentLaw, Kernel.boolKernel_apply, bernoulliMeasure_real_apply]

private lemma coarse_ignorability :
    (fun ω => (coarseResponse1 ω, coarseResponse0 ω)) ⟂ᵢ[coarseCovariate,
      measurable_of_finite _; coarsePopulation] Prod.snd := by
  have h := propensity_score_balancing_strong_ignorability (B := Bool × Bool)
    coarsePopulation Prod.fst Prod.snd coarseResponse1 coarseResponse0
    (fun x => propensity x.1) measurable_fst measurable_snd
    (measurable_of_finite _) (measurable_of_finite _) Integrable.of_finite Integrable.of_finite
    (measurable_of_finite _) full_propensity_version
  have hbal : Prod.fst ⟂ᵢ[(fun x : Bool × (Bool × Bool) => (x.1, x.2.1)) ∘ Prod.fst,
      (measurable_of_finite _).comp measurable_fst; coarsePopulation] Prod.snd := by
    apply (h.2.2.1 (fun x => (x.1, x.2.1)) (measurable_of_finite _)).2
    exact ⟨coarsePropensity, measurable_of_finite _, Filter.Eventually.of_forall fun _ => rfl⟩
  exact hbal.comp (measurable_of_finite (fun x : Bool × (Bool × Bool) =>
    ((if x.1 then 3 else 1 : ℝ) + (if x.2.1 then 2 else 0) + (if x.2.2 then 1 else 0),
      (if x.2.1 then 1 else 0 : ℝ) + (if x.2.2 then 1 else 0)))) measurable_id

private lemma fair_atom (x : Bool) : covariateLaw {x} = 1 / 2 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).1
  change covariateLaw.real {x} = (1 / 2 : ENNReal).toReal
  cases x <;> norm_num [covariateLaw, bernoulliMeasure_real_apply]

private lemma full_covariate_atom (s a u : Bool) :
    fullCovariateLaw {(s, (a, u))} = 1 / 8 := by
  unfold fullCovariateLaw
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod, fair_atom, fair_atom, fair_atom]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top]) (by simp)).1
  norm_num

private lemma coarse_atom (s a u z : Bool) :
    coarsePopulation {((s, (a, u)), z)} = if s = z then 3 / 32 else 1 / 32 := by
  classical
  have ht : fullTreatmentLaw (s, (a, u)) {z} = if s = z then 3 / 4 else 1 / 4 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (by split_ifs <;> simp [ENNReal.div_eq_top])).1
    change (fullTreatmentLaw (s, (a, u))).real {z} =
      (if s = z then 3 / 4 else 1 / 4 : ENNReal).toReal
    cases s <;> cases z <;> norm_num [fullTreatmentLaw, Kernel.comap_apply,
      treatmentLaw, Kernel.boolKernel_apply, bernoulliMeasure_real_apply]
  rw [← Set.singleton_prod_singleton]
  unfold coarsePopulation
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
  simp only [lintegral_singleton, full_covariate_atom, ht]
  split_ifs <;> apply (ENNReal.toReal_eq_toReal_iff'
    (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
    (by simp [ENNReal.div_eq_top])).1 <;> norm_num

private lemma coarse_covariate_mass (s a : Bool) :
    coarsePopulation.map coarseCovariate {(s, a)} = 1 / 4 := by
  classical
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  rw [← lintegral_indicator_one (Set.toFinite _ |>.measurableSet), lintegral_fintype]
  cases s <;> cases a <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coarseCovariate,
    Set.indicator, coarse_atom] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp)).1 <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top, ENNReal.div_eq_top]

private lemma coarse_score_mass (s : Bool) :
    coarsePopulation.map (coarsePropensity ∘ coarseCovariate) {propensity s} = 1 / 2 := by
  classical
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  rw [← lintegral_indicator_one (Set.toFinite _ |>.measurableSet), lintegral_fintype]
  cases s <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coarseCovariate, coarsePropensity,
    Function.comp_def, propensity, Set.indicator, coarse_atom] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp)).1 <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top, ENNReal.div_eq_top]

private lemma coarse_joint_true_mass (s a : Bool) :
    coarsePopulation.map (fun ω => (coarseCovariate ω, ω.2)) ({(s, a)} ×ˢ {true}) =
      (if s then 3 / 16 else 1 / 16) := by
  classical
  rw [Measure.map_apply (measurable_of_finite _) (Set.toFinite _ |>.measurableSet)]
  rw [← lintegral_indicator_one (Set.toFinite _ |>.measurableSet), lintegral_fintype]
  cases s <;> cases a <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coarseCovariate,
    propensity, Set.indicator, coarse_atom] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])).1 <;>
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.mul_eq_top, ENNReal.div_eq_top]

private lemma coarse_propensity_version :
    coarsePropensity =ᵐ[coarsePopulation.map coarseCovariate]
      treatmentProbability coarsePopulation Prod.snd coarseCovariate true := by
  apply Filter.Eventually.of_forall
  rintro ⟨s, a⟩
  change propensity s = (condDistrib Prod.snd coarseCovariate coarsePopulation (s, a) {true}).toReal
  rw [condDistrib_apply_of_ne_zero (measurable_of_finite _) measurable_snd (s, a)
    (by rw [coarse_covariate_mass]; norm_num), coarse_covariate_mass, coarse_joint_true_mass]
  cases s <;> norm_num [propensity]

private lemma coarse_conditional_atom (s t a u z : Bool) :
    condDistrib id (coarsePropensity ∘ coarseCovariate) coarsePopulation (propensity s)
      {((t, (a, u)), z)} =
        if t = s then (if t = z then 3 / 16 else 1 / 16) else 0 := by
  classical
  rw [condDistrib_apply_of_ne_zero (measurable_of_finite _) measurable_id (propensity s)
    (by rw [coarse_score_mass]; norm_num), coarse_score_mass,
    Measure.map_apply (measurable_of_finite _) (Set.toFinite _ |>.measurableSet)]
  have hset : (fun ω : CoarseUnit => ((coarsePropensity ∘ coarseCovariate) ω, ω)) ⁻¹'
      ({propensity s} ×ˢ {((t, (a, u)), z)}) =
        if t = s then {((t, (a, u)), z)} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
    by_cases h : t = s
    · subst t
      simp only [eq_self, ite_true, Set.mem_singleton_iff]
      constructor
      · exact fun hω => hω.2
      · intro hω
        subst ω
        exact ⟨rfl, rfl⟩
    · simp only [ite_eq_right h, Set.mem_empty_iff_false, iff_false, not_and]
      intro hscore hω
      subst ω
      have hts : t = s := by
        cases t <;> cases s <;>
          norm_num [coarsePropensity, coarseCovariate, Function.comp_def, propensity] at hscore <;>
          rfl
      exact h hts
  simp only [id_eq]
  rw [hset]
  cases s <;> cases t <;> cases z <;> norm_num [coarse_atom] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])
      (by simp [ENNReal.div_eq_top])).1 <;> norm_num [ENNReal.coe_toReal]

private lemma coarse_ae_at {P : ℝ → Prop}
    (h : ∀ᵐ s ∂coarsePopulation.map (coarsePropensity ∘ coarseCovariate), P s)
    (s : Bool) : P (propensity s) := by
  have hω := ae_of_ae_map (measurable_of_finite _).aemeasurable h
  exact ae_iff_of_countable.mp hω ((s, (false, false)), false)
    (by rw [coarse_atom]; cases s <;> norm_num)

private lemma coarse_conditional_integral (f : CoarseUnit → ℝ) (s : Bool) :
    (∫ ω, f ω ∂condDistrib id (coarsePropensity ∘ coarseCovariate) coarsePopulation
      (propensity s)) =
      ∑ t : Bool, ∑ a : Bool, ∑ u : Bool, ∑ z : Bool,
        (if t = s then (if t = z then 3 / 16 else 1 / 16) else 0) * f ((t, (a, u)), z) := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_prod_type, measureReal_def, coarse_conditional_atom,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_ofNat,
    smul_eq_mul]

private lemma coarse_conditional_moment (r : CoarseUnit → ℝ) (s z : Bool) :
    (∫ y : ℝ × Bool, if y.2 = z then y.1 else 0
      ∂condDistrib (fun ω => (r ω, ω.2)) (coarsePropensity ∘ coarseCovariate)
        coarsePopulation (propensity s)) =
      ∑ t : Bool, ∑ a : Bool, ∑ u : Bool, ∑ v : Bool,
        (if t = s then (if t = v then 3 / 16 else 1 / 16) else 0) *
          (if v = z then r ((t, (a, u)), v) else 0) := by
  have hc := coarse_ae_at (condDistrib_comp (μ := coarsePopulation)
    (X := coarsePropensity ∘ coarseCovariate) (Y := id)
    (measurable_of_finite _).aemeasurable measurable_id.aemeasurable
    (measurable_of_finite (fun ω => (r ω, ω.2)))) s
  change condDistrib (fun ω => (r ω, ω.2)) (coarsePropensity ∘ coarseCovariate)
    coarsePopulation (propensity s) =
      ((condDistrib id (coarsePropensity ∘ coarseCovariate) coarsePopulation).map
        (fun ω => (r ω, ω.2))) (propensity s) at hc
  rw [hc, Kernel.map_apply _ (measurable_of_finite _)]
  have hm : Measurable (fun y : ℝ × Bool => if y.2 = z then y.1 else 0) :=
    measurable_fst.ite (measurable_snd (measurableSet_singleton z)) measurable_const
  rw [integral_map (measurable_of_finite _).aemeasurable hm.aestronglyMeasurable]
  exact coarse_conditional_integral (fun ω => if ω.2 = z then r ω else 0) s

private lemma coarse_treatment_probability (s z : Bool) :
    treatmentProbability coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      z (propensity s) = if s = z then 3 / 4 else 1 / 4 := by
  have hc := coarse_ae_at (condDistrib_comp (μ := coarsePopulation)
    (X := coarsePropensity ∘ coarseCovariate) (Y := id)
    (measurable_of_finite _).aemeasurable measurable_id.aemeasurable measurable_snd) s
  change condDistrib Prod.snd (coarsePropensity ∘ coarseCovariate) coarsePopulation
    (propensity s) =
      ((condDistrib id (coarsePropensity ∘ coarseCovariate) coarsePopulation).map Prod.snd)
        (propensity s) at hc
  unfold treatmentProbability
  rw [hc, Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd
    (measurableSet_singleton _)]
  rw [← lintegral_indicator_one (Set.toFinite _ |>.measurableSet), lintegral_fintype]
  cases s <;> cases z <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool,
    Set.indicator, coarse_conditional_atom, ENNReal.toReal_add,
    ENNReal.mul_eq_top, ENNReal.div_eq_top]

private lemma coarse_treatment_means (s : Bool) :
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse1 true (propensity s) = (if s then 9 / 2 else 5 / 2) ∧
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse0 false (propensity s) = 1 := by
  unfold treatmentMean
  rw [coarse_conditional_moment, coarse_conditional_moment,
    coarse_treatment_probability, coarse_treatment_probability]
  cases s <;> norm_num [Fintype.sum_bool, coarseResponse1, coarseResponse0]

private lemma coarse_conditional_difference (s : Bool) :
    (∫ y : ℝ, y ∂condDistrib (fun ω => coarseResponse1 ω - coarseResponse0 ω)
      (coarsePropensity ∘ coarseCovariate) coarsePopulation (propensity s)) =
        if s then 7 / 2 else 3 / 2 := by
  have hc := coarse_ae_at (condDistrib_comp (μ := coarsePopulation)
    (X := coarsePropensity ∘ coarseCovariate) (Y := id)
    (measurable_of_finite _).aemeasurable measurable_id.aemeasurable
    (measurable_of_finite (fun ω => coarseResponse1 ω - coarseResponse0 ω))) s
  change condDistrib (fun ω => coarseResponse1 ω - coarseResponse0 ω)
    (coarsePropensity ∘ coarseCovariate) coarsePopulation (propensity s) =
      ((condDistrib id (coarsePropensity ∘ coarseCovariate) coarsePopulation).map
        (fun ω => coarseResponse1 ω - coarseResponse0 ω)) (propensity s) at hc
  rw [hc, Kernel.map_apply _ (measurable_of_finite _),
    integral_map (f := fun y : ℝ => y) (measurable_of_finite _).aemeasurable
      measurable_id.aestronglyMeasurable]
  rw [coarse_conditional_integral]
  cases s <;> norm_num [Fintype.sum_bool, coarseResponse1, coarseResponse0]

example :
    (false, false) ≠ (false, true) ∧
    coarsePropensity (false, false) = coarsePropensity (false, true) ∧
    coarsePopulation.map coarseCovariate {(false, false)} = 1 / 4 ∧
    coarsePopulation.map coarseCovariate {(false, true)} = 1 / 4 ∧
    coarsePopulation.map coarseCovariate {(true, false)} = 1 / 4 ∧
    coarsePopulation.map coarseCovariate {(true, true)} = 1 / 4 := by
  simp [coarsePropensity, coarse_covariate_mass]

example :
    coarseCovariate ((false, (false, false)), false) =
      coarseCovariate ((false, (false, true)), false) ∧
    coarseResponse1 ((false, (false, false)), false) ≠
      coarseResponse1 ((false, (false, true)), false) ∧
    coarseResponse0 ((false, (false, false)), false) ≠
      coarseResponse0 ((false, (false, true)), false) := by
  norm_num [coarseCovariate, coarseResponse1, coarseResponse0]

example (s : Bool) :
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse1 true (propensity s) = (if s then 9 / 2 else 5 / 2) ∧
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse0 false (propensity s) = 1 ∧
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse1 true (propensity s) -
      treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse0 false (propensity s) = (if s then 7 / 2 else 3 / 2) ∧
    treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse1 true (propensity s) -
      treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse0 false (propensity s) =
      ∫ y : ℝ, y ∂condDistrib (fun ω => coarseResponse1 ω - coarseResponse0 ω)
        (coarsePropensity ∘ coarseCovariate) coarsePopulation (propensity s) := by
  rw [(coarse_treatment_means s).1, (coarse_treatment_means s).2,
    coarse_conditional_difference]
  cases s <;> norm_num

example :
    ((fun ω => (coarseResponse1 ω, coarseResponse0 ω)) ⟂ᵢ[
      coarsePropensity ∘ coarseCovariate,
      (measurable_of_finite coarsePropensity).comp (measurable_of_finite coarseCovariate);
      coarsePopulation] Prod.snd) ∧
    (∀ᵐ s ∂coarsePopulation.map (coarsePropensity ∘ coarseCovariate),
      0 < treatmentProbability coarsePopulation Prod.snd
        (coarsePropensity ∘ coarseCovariate) true s ∧
      treatmentProbability coarsePopulation Prod.snd
        (coarsePropensity ∘ coarseCovariate) true s < 1) ∧
    Integrable (fun s => treatmentMean coarsePopulation Prod.snd
      (coarsePropensity ∘ coarseCovariate) coarseResponse1 true s -
      treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse0 false s) (coarsePopulation.map (coarsePropensity ∘ coarseCovariate)) ∧
    ((fun s => treatmentMean coarsePopulation Prod.snd
      (coarsePropensity ∘ coarseCovariate) coarseResponse1 true s -
      treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse0 false s) =ᵐ[coarsePopulation.map (coarsePropensity ∘ coarseCovariate)]
      fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => coarseResponse1 ω - coarseResponse0 ω)
        (coarsePropensity ∘ coarseCovariate) coarsePopulation s) ∧
    (∫ s, treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
      coarseResponse1 true s - treatmentMean coarsePopulation Prod.snd
        (coarsePropensity ∘ coarseCovariate) coarseResponse0 false s
      ∂coarsePopulation.map (coarsePropensity ∘ coarseCovariate)) = 5 / 2 ∧
    (∫ ω, coarseResponse1 ω - coarseResponse0 ω ∂coarsePopulation) = 5 / 2 := by
  have h := propensity_score_balancing_strong_ignorability (B := ℝ)
    coarsePopulation coarseCovariate Prod.snd coarseResponse1 coarseResponse0 coarsePropensity
    (measurable_of_finite _) measurable_snd (measurable_of_finite _) (measurable_of_finite _)
    Integrable.of_finite Integrable.of_finite (measurable_of_finite _) coarse_propensity_version
  have hov : ∀ x, 0 < coarsePropensity x ∧ coarsePropensity x < 1 := by
    rintro ⟨s, a⟩
    cases s <;> norm_num [coarsePropensity, propensity]
  have hid := h.2.2.2 coarse_ignorability hov coarsePropensity (measurable_of_finite _) h.1
  have hate : (∫ ω, coarseResponse1 ω - coarseResponse0 ω ∂coarsePopulation) = 5 / 2 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def, coarse_atom,
      coarseResponse1, coarseResponse0]
  have haverage : (∫ s, treatmentMean coarsePopulation Prod.snd
      (coarsePropensity ∘ coarseCovariate) coarseResponse1 true s -
      treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse0 false s
      ∂coarsePopulation.map (coarsePropensity ∘ coarseCovariate)) = 5 / 2 := by
    rw [integral_map (measurable_of_finite _).aemeasurable hid.2.2.1.aestronglyMeasurable]
    have hm (ω : CoarseUnit) : treatmentMean coarsePopulation Prod.snd
        (coarsePropensity ∘ coarseCovariate) coarseResponse1 true
          ((coarsePropensity ∘ coarseCovariate) ω) -
        treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
          coarseResponse0 false ((coarsePropensity ∘ coarseCovariate) ω) =
        if ω.1.1 then 7 / 2 else 3 / 2 := by
      change treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
        coarseResponse1 true (propensity ω.1.1) -
        treatmentMean coarsePopulation Prod.snd (coarsePropensity ∘ coarseCovariate)
          coarseResponse0 false (propensity ω.1.1) = _
      rw [(coarse_treatment_means _).1, (coarse_treatment_means _).2]
      cases ω.1.1 <;> norm_num
    simp only [hm]
    rw [integral_fintype Integrable.of_finite]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, measureReal_def, coarse_atom]
  exact ⟨hid.1, hid.2.1, hid.2.2.1, hid.2.2.2.1, haverage, hate⟩

end DomainsTest.Biology.PropensityScore
