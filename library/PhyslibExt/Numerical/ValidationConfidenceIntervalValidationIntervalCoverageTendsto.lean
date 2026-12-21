/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Numerical.ValidationConfidenceInterval
import MathlibExt.Probability.ClassicalLimitTheorems
import MathlibExt.Probability.Statistics.Slutsky
import MathlibExt.Probability.Statistics.Resampling.BootstrapQuantile
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic coverage of the validation confidence interval

## i. Main result

`PhyslibExt.ValidationConfidenceInterval.validationInterval_coverage_tendsto` proves
asymptotic coverage for independent, identically distributed measurements with finite,
positive variance, using the sample standard deviation and Student t critical points.
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ContinuousDistributions
open MathlibExt.Probability.FiniteProbability
open scoped Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_sampleStdDev (X : ℕ → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (sampleStdDev X n) P := by
  have hm : AEMeasurable (fun ω => sampleMean (fun i : Fin n => X i ω)) P := by
    simp only [sampleMean_eq_sum_div, Fintype.card_fin]
    simpa only [Finset.sum_apply] using
      (Finset.aemeasurable_sum Finset.univ (fun (i : Fin n) _ => hX i)).div_const (n : ℝ)
  change AEMeasurable (fun ω => Real.sqrt (sampleVarUnbiased (fun i : Fin n => X i ω))) P
  simp only [sampleVarUnbiased_eq_sum_div, Fintype.card_fin]
  simpa only [Finset.sum_apply, Pi.pow_apply, Pi.sub_apply] using
    ((Finset.aemeasurable_sum Finset.univ
      (fun (i : Fin n) _ => ((hX i).sub hm).pow_const 2)).div_const ((n : ℝ) - 1)).sqrt

private lemma ae_tendsto_sampleStdDev (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleStdDev X n ω) atTop
      (𝓝 (Real.sqrt (variance (X 0) P))) := by
  have hm := ae_tendsto_sampleMean (hSq.integrable one_le_two)
    (fun _ _ hij => hIndep.indepFun hij) hIdent
  have hsq := ae_tendsto_sampleMean hSq.integrable_sq
    (fun i j hij => (hIndep.indepFun hij).comp (measurable_id.pow_const 2)
      (measurable_id.pow_const 2))
    (fun i => (hIdent i).comp (measurable_id.pow_const 2))
  simp only [Function.comp_apply, id_eq] at hsq
  have hfactor : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  filter_upwards [hm, hsq] with ω hmω hsqω
  have hv := hfactor.mul (hsqω.sub (hmω.pow 2))
  have hvar : variance (X 0) P = (∫ z, (X 0 z) ^ 2 ∂P) - (∫ z, X 0 z ∂P) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hSq
  rw [one_mul, ← hvar] at hv
  refine Real.continuous_sqrt.continuousAt.tendsto.comp (hv.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [sampleVarUnbiased_eq_mul_sampleVar, sampleVar, sum_sq_sub_sampleMean,
    Fintype.card_fin, sampleMean_eq_sum_div, sampleMean_eq_sum_div, Fintype.card_fin]
  field_simp

private lemma standardized_mean_tendsto (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt (n : ℝ) *
        (sampleMean (fun i : Fin n => X i ω) - ∫ z, X 0 z ∂P) /
          Real.sqrt (variance (X 0) P)) atTop id (fun _ => P) (gaussianReal 0 1) := by
  have h := CDIS.clt_standardized
    (HasLaw.id : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1)) hSq hIndep hIdent hVar
  refine h.congr_eventually ?_ ?_
  · intro n
    have hm : AEMeasurable (fun ω => sampleMean (fun i : Fin n => X i ω)) P := by
      simp only [sampleMean_eq_sum_div, Fintype.card_fin]
      simpa only [Finset.sum_apply] using (Finset.aemeasurable_sum Finset.univ
        (fun (i : Fin n) _ => (hIdent i).aemeasurable_fst)).div_const (n : ℝ)
    exact ((hm.sub aemeasurable_const).const_mul _).div_const _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all _ fun ω => ?_
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hs : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hσ : Real.sqrt (variance (X 0) P) ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
    dsimp only
    rw [sampleMean_fin_eq_sum_range_div]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

private lemma studentized_mean_tendsto (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P) :
    TendstoInDistribution (studentTPivot X (∫ z, X 0 z ∂P)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hσ : Real.sqrt (variance (X 0) P) ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
  have hS : TendstoInMeasure P (fun n ω => sampleStdDev X n ω /
      Real.sqrt (variance (X 0) P)) atTop (fun _ => (1 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      ((aemeasurable_sampleStdDev X (fun i => (hIdent i).aemeasurable_fst) n).div_const
        (Real.sqrt (variance (X 0) P))).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_sampleStdDev X hIndep hIdent hSq] with ω hω
    simpa only [div_self hσ] using hω.div_const (Real.sqrt (variance (X 0) P))
  have h := (standardized_mean_tendsto X hIndep hIdent hSq hVar).div_of_tendstoInMeasure_const
    one_ne_zero hS
      (fun n => (aemeasurable_sampleStdDev X
        (fun i => (hIdent i).aemeasurable_fst) n).div_const _)
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only [studentTPivot, div_div_div_cancel_right₀ hσ]

private lemma tendsto_studentT_critical {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => cdfQuantile (studentTMeasure (n - 1)) u) atTop
      (𝓝 (cdfQuantile (gaussianReal 0 1) u)) := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) Q := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw
  have hIdent : ∀ i, IdentDistrib (Y i) (Y 0) Q Q := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, (hY i).map_eq.trans (hY 0).map_eq.symm⟩
  have hIndep : iIndepFun Y Q := iIndepFun_infinitePi (fun _ => measurable_id)
  have hSq : MemLp (Y 0) 2 Q := (hY 0).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hVar : variance (Y 0) Q = 1 := by
    rw [(hY 0).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hmean : (∫ z, Y 0 z ∂Q) = 0 := by
    rw [(hY 0).integral_eq, integral_id_gaussianReal]
  have hlim := studentized_mean_tendsto Y hIndep hIdent hSq (by rw [hVar]; norm_num)
  have hcrit := tendsto_cdfQuantile_of_tendstoInDistribution hlim
    (F := cdf (gaussianReal 0 1))
    (fun x => by rw [Measure.map_id, cdf_eq_real])
    (continuous_cdf_gaussianReal 0 one_ne_zero)
    (strictMono_cdf_gaussianReal 0 one_ne_zero) hu
  rw [Measure.map_id] at hcrit
  refine hcrit.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlaw : HasLaw (studentTPivot Y 0 n) (studentTMeasure (n - 1)) Q := by
    apply StudentTPivotLaw.hasLaw_pivot (σ := 1)
    refine ⟨hn, zero_lt_one, hIndep.precomp Fin.val_injective, ?_⟩
    intro i hi
    simpa using hY i
  rw [hmean, hlaw.map_eq]

private lemma tendsto_acceptance {A B : ℕ → Ω → ℝ} {q : ℝ}
    (hA : TendstoInDistribution A atTop id (fun _ => P) (gaussianReal 0 1))
    (hB : TendstoInMeasure P B atTop (fun _ => q))
    (hBm : ∀ n, AEMeasurable (B n) P) :
    Tendsto (fun n => P.real {ω | |A n ω| ≤ B n ω}) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-q) q))) := by
  let C : Set (ℝ × ℝ) := {p | |p.1| ≤ p.2}
  have hC : MeasurableSet C := measurableSet_le (by fun_prop) (by fun_prop)
  have hpair := hA.prodMk_of_tendstoInMeasure_const A B id hB hBm
  have hfront : frontier C ⊆ {p : ℝ × ℝ | |p.1| = p.2} :=
    frontier_le_subset_eq (by fun_prop) (by fun_prop)
  have hnull : (gaussianReal 0 1).map (fun x => (x, q)) (frontier C) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    refine measure_mono_null hfront ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    refine measure_mono_null (t := {q, -q}) ?_ ((Set.toFinite _).measure_zero _)
    intro x (hx : |x| = q)
    rcases abs_choice x with hx' | hx'
    · exact Or.inl (by linarith)
    · exact Or.inr (by simp only [Set.mem_singleton_iff]; linarith)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hpair.tendsto hnull
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [Measure.map_apply (by fun_prop) hC] at h
  have hset : (fun x : ℝ => (x, q)) ⁻¹' C = Set.Icc (-q) q := by
    ext x
    change |x| ≤ q ↔ -q ≤ x ∧ x ≤ q
    exact abs_le
  simp only [id_eq] at h
  rw [hset] at h
  have h' : Tendsto (fun n => P {ω | |A n ω| ≤ B n ω}) atTop
      (𝓝 ((gaussianReal 0 1) (Set.Icc (-q) q))) :=
    h.congr (fun n => Measure.map_apply_of_aemeasurable (hpair.forall_aemeasurable n) hC)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h'

private lemma gaussian_critical_coverage {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (Set.Icc
      (-cdfQuantile (gaussianReal 0 1) (1 - α / 2))
      (cdfQuantile (gaussianReal 0 1) (1 - α / 2))) = 1 - α := by
  let q := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
  have hq : 0 < q := cdfQuantile_gaussianReal_pos
    ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcdf : cdf (gaussianReal 0 1) q = 1 - α / 2 :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hIio : (gaussianReal 0 1).real (Set.Iio (-q)) = cdf (gaussianReal 0 1) (-q) := by
    rw [measureReal_Iio_gaussianReal 0 (-q) one_ne_zero]
    simp
  have hdiff : Set.Iic q \ Set.Iio (-q) = Set.Icc (-q) q := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_Icc, not_lt]
    tauto
  rw [← hdiff, measureReal_sdiff (Set.Iio_subset_Iic_self.trans
    (Set.Iic_subset_Iic.2 (by linarith))) measurableSet_Iio,
    ← cdf_eq_real, hIio, cdf_gaussianReal_neg, hcdf]
  ring

end Helpers

/-- For an i.i.d. sequence of measurements with finite, positive variance, the coverage probability
of the validation interval for the fixed prediction minus the population mean tends to `1 - α`
for `0 < α < 1`. The interval uses the first `n` observations and the upper `α/2` Student t
critical point for `n - 1` degrees of freedom; values with `n < 2` do not affect the limit. -/
public theorem validationInterval_coverage_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => P.real {ω | model - (∫ z, X 0 z ∂P) ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α))
    := by
  have hσ : Real.sqrt (variance (X 0) P) ≠ 0 := (Real.sqrt_pos.mpr hVar).ne'
  have hXm : ∀ i, AEMeasurable (X i) P := fun i => (hIdent i).aemeasurable_fst
  have hq := tendsto_studentT_critical
    (u := 1 - α / 2) ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hB : TendstoInMeasure P
      (fun n ω => cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2) *
        sampleStdDev X n ω / Real.sqrt (variance (X 0) P)) atTop
      (fun _ => cdfQuantile (gaussianReal 0 1) (1 - α / 2)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n =>
      (((aemeasurable_sampleStdDev X hXm n).const_mul _).div_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_sampleStdDev X hIndep hIdent hSq] with ω hω
    simpa only [mul_div_cancel_right₀ _ hσ] using
      (hq.mul hω).div_const (Real.sqrt (variance (X 0) P))
  have h := tendsto_acceptance (standardized_mean_tendsto X hIndep hIdent hSq hVar) hB
    (fun n => ((aemeasurable_sampleStdDev X hXm n).const_mul _).div_const _)
  rw [gaussian_critical_coverage hα] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1
  ext ω
  have hnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hσpos : 0 < Real.sqrt (variance (X 0) P) := Real.sqrt_pos.mpr hVar
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_validationInterval_iff]
  simp only [validationErrorEstimate, show model - sampleMean (fun i : Fin n => X i ω) -
    (model - ∫ z, X 0 z ∂P) = -(sampleMean (fun i : Fin n => X i ω) -
      ∫ z, X 0 z ∂P) by ring, abs_neg]
  rw [abs_div, abs_mul, abs_of_pos hσpos, abs_of_pos hnpos,
    div_le_div_iff_of_pos_right hσpos, le_div_iff₀ hnpos]
  simp only [sampleStdDev]
  rw [mul_comm]

end PhyslibExt.ValidationConfidenceInterval
