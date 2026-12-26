/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.PolyaAeppliFellerLaws
import MathlibExt.Probability.BranchingProcess.FellerDiffusion
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A critical Feller population at its founding time

At initial mass one and elapsed time two, take a Poisson number of uniform ancestral labels in
`(0, 1]`, each carrying an independent exponential descendant mass of mean one.
-/

namespace PolyaAeppliFellerLawsTest

open WantedExt.Biology.PolyaAeppliFellerWanted
open MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Probability.FellerBranchingDiffusion
open scoped NNReal ENNReal

private abbrev Mark := ℝ × ℝ≥0
private noncomputable def labels := volume.restrict (Ioc (0 : ℝ) 1)
private noncomputable def marks := erlang 1 1
private local instance labelsProb : IsProbabilityMeasure labels :=
  ⟨by simp [labels, Real.volume_Ioc]⟩
private local instance marksProb : IsProbabilityMeasure marks := by
  simp only [marks, erlang, one_ne_zero, ite_false]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num))

private noncomputable def families {k : ℕ} (x : Fin k → Mark) : FiniteMeasure ℝ :=
  ⟨∑ i, (x i).2 • Measure.dirac (x i).1, inferInstance⟩

private lemma measurable_families (k : ℕ) : Measurable (families (k := k)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun x : Fin k → Mark ↦ (∑ i, (x i).2 • Measure.dirac (x i).1 : Measure ℝ) A)
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hA]
  apply Finset.measurable_sum; intro i _
  change Measurable (fun x : Fin k → Mark ↦ ((x i).2 : ℝ≥0∞) * A.indicator 1 (x i).1)
  exact (by fun_prop : Measurable (fun x : Fin k → Mark ↦ ((x i).2 : ℝ≥0∞))).mul
    ((measurable_one.indicator hA).comp (measurable_pi_apply i).fst)

private noncomputable def population : Measure (FiniteMeasure ℝ) :=
  Measure.sum fun k : ℕ ↦ (poissonMeasure 1 {k}) •
    (Measure.pi (fun _ : Fin k ↦ labels.prod marks)).map families

private local instance populationProb : IsProbabilityMeasure population := by
  constructor
  rw [population, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.map_apply (measurable_families _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]
  simpa only [lintegral_countable', one_mul, lintegral_one] using
    (show (∫⁻ _ : ℕ, 1 ∂poissonMeasure 1) = 1 from by simp)

private lemma bounded_laplace_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ exp (-f x)) μ :=
  (integrable_const (1 : ℝ)).mono' hm.neg.exp.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]; exact neg_nonpos.mpr (hf x))

private lemma critical_functional (f : ℝ → ℝ≥0) (hm : Measurable f) :
    (∫ M : FiniteMeasure ℝ, exp (-(∫ a, (f a : ℝ) ∂(M : Measure ℝ))) ∂population) =
      exp (-(∫ a in Ioc (0 : ℝ) 1, fellerLaplaceExponent 0 2 (f a))) := by
  let T (M : FiniteMeasure ℝ) := ∫ a, (f a : ℝ) ∂(M : Measure ℝ)
  have hmT : Measurable T := by
    have hf : Measurable (fun a : ℝ ↦ ENNReal.ofReal (f a : ℝ)) := by fun_prop
    have hme : Measurable (fun M : FiniteMeasure ℝ ↦
        ∫⁻ a, ENNReal.ofReal (f a : ℝ) ∂(M : Measure ℝ)) :=
      (Measure.measurable_lintegral hf).comp
        (measurable_subtype_coe : Measurable (fun M : FiniteMeasure ℝ ↦ M.toMeasure))
    have he (M : FiniteMeasure ℝ) : T M =
        (∫⁻ a, ENNReal.ofReal (f a : ℝ) ∂(M : Measure ℝ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun a ↦ (f a).2)
        ((by fun_prop : Measurable ((↑) : ℝ≥0 → ℝ)).comp hm).aestronglyMeasurable
    simpa only [funext he] using hme.ennreal_toReal
  let u (z : Mark) := exp (-((f z.1 : ℝ) * z.2))
  let D := labels.prod marks
  have hmprod : Measurable (fun z : Mark ↦ (f z.1 : ℝ) * z.2) := by fun_prop
  have hu := bounded_laplace_integrable D hmprod (fun z ↦ mul_nonneg (f z.1).2 z.2.2)
  let p := ∫ z, u z ∂D
  have htuple (k : ℕ) (x : Fin k → Mark) : exp (-T (families x)) = ∏ i, u (x i) := by
    change exp (-(∫ a, (f a : ℝ) ∂∑ i, (x i).2 • Measure.dirac (x i).1)) = _
    rw [integral_finsetSum_measure]
    · simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
        ← Finset.sum_neg_distrib, Real.exp_sum, u, mul_comm]
    · intro i _; exact (integrable_dirac (by finiteness)).smul_measure_nnreal
  have ht := bounded_laplace_integrable population hmT
    (fun M ↦ integral_nonneg (fun a ↦ (f a).2))
  change (∫ M, exp (-T M) ∂population) = _
  rw [population, integral_sum_measure ht]
  have hk (k : ℕ) : (∫ M, exp (-T M) ∂((Measure.pi (fun _ : Fin k ↦ D)).map families)) = p^k := by
    rw [integral_map (f := fun M ↦ exp (-T M)) (measurable_families k).aemeasurable
      hmT.neg.exp.aestronglyMeasurable]
    simp_rw [htuple]
    rw [integral_fintype_prod_eq_pow u, Fintype.card_fin]
  change (∑' k : ℕ, ∫ M, exp (-T M) ∂(poissonMeasure 1 {k}) •
    ((Measure.pi (fun _ : Fin k ↦ D)).map families)) = _
  simp_rw [integral_smul_measure, smul_eq_mul, hk, ← measureReal_def, poissonMeasure_real_singleton]
  have hseries := (NormedSpace.expSeries_div_hasSum_exp p).mul_left (exp (-1 : ℝ))
  rw [← Real.exp_eq_exp_ℝ] at hseries
  have hmean (a : ℝ) : (∫ t : ℝ≥0, u (a, t) ∂marks) = 1 / (1 + f a) := by
    have hpos (t : ℝ≥0) := (exp_pos (-((f a : ℝ) * t))).le
    change (∫ t : ℝ≥0, exp (-((f a : ℝ) * t)) ∂erlang 1 1) = _
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hpos) (by fun_prop)]
    have hl := lintegral_exp_neg_mul_erlang 1 (by norm_num : (0 : ℝ) < 1) (u := (f a : ℝ))
      (f a).coe_nonneg
    exact (congrArg ENNReal.toReal hl).trans (by
      rw [pow_one, ENNReal.toReal_ofReal (by positivity)])
  have hdiff : p - 1 = -(∫ a in Ioc (0 : ℝ) 1, fellerLaplaceExponent 0 2 (f a)) := by
    have hfb : Integrable (fun a : ℝ ↦ 1 / (1 + (f a : ℝ))) labels :=
      (integrable_const (1 : ℝ)).mono'
        (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (f a).coe_nonneg))
    change (∫ z, u z ∂labels.prod marks) - 1 = _
    rw [integral_prod u hu]; simp_rw [hmean]
    conv_lhs => rhs; rw [show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂labels by simp]
    rw [← integral_sub hfb (integrable_const _), ← integral_neg]
    apply integral_congr_ae; filter_upwards with a
    simp [fellerLaplaceExponent]; field_simp; ring
  calc
    _ = exp (-1) * exp p := by
      rw [← hseries.tsum_eq]; apply tsum_congr; intro k; simp; ring
    _ = _ := by rw [← exp_add, ← hdiff]; congr 1; ring

private theorem critical_witness : IsFellerFamilyLaw population (fun _ ↦ 1) id 0 1 (2-2) 2 := by
  refine ⟨measurable_const, measurable_id, ?_, ?_⟩
  · intro q; simp [fellerLaplaceExponent]
  · intro f hf _ B _
    by_cases hb : (1 : ℝ≥0) ∈ B
    · simpa [hb] using critical_functional f hf
    · simp [hb]

-- At the initial-time cut this positive-mass population has a Poisson(1) founder count.
example : HasLaw (fun M : FiniteMeasure ℝ ↦ wholeAncestorCount M)
    (poissonMeasure 1) population := by
  have h := (feller_ancestor_laws population (fun _ ↦ 1) id 0 1 2 2 (by norm_num) (by norm_num)
    le_rfl critical_witness).2.2.1 rfl
  norm_num [fellerMu] at h
  exact h

-- Two sampled descendants can share an ancestor even when several founders survived.
example : sampleAncestorProb population id 2 1 =
    2 * ∑' k : ℕ, if 1 ≤ k then (k : ℝ≥0∞) / (k.ascFactorial 2 : ℝ≥0∞) *
      (cond population {M | 0 < wholeAncestorCount M}) {M | wholeAncestorCount M = k} else 0 := by
  have h := (feller_ancestor_laws population (fun _ ↦ 1) id 0 1 2 2 (by norm_num) (by norm_num)
    le_rfl critical_witness).2.2.2 2 (by decide) 1 (by decide) (by decide)
  norm_num [Nat.factorial] at h
  exact h

example : fellerP 0 1 2 = 1 / 2 := by norm_num [fellerP]

end PolyaAeppliFellerLawsTest
