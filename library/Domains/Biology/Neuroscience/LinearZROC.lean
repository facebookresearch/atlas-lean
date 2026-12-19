/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BerryEsseenModel
public import Mathlib.Logic.Function.Basic

/-!
# Linear zROC of the Gaussian recognition-memory model

In the unequal-variance signal-detection model of recognition memory, new items produce
standard normal memory strengths and old items produce strengths with law `N(μ, σ²)`,
for real parameters with `σ > 0`. `falseAlarmRate c` and `hitRate μ σ c` are the
probabilities that new and old items exceed the old/new criterion `c`, and `normalScore`
inverts the standard normal CDF on `(0, 1)`. `linear_zROC` shows that every real criterion
gives false-alarm and hit rates strictly between zero and one, with normal scores `-c`
and `(μ - c) / σ`, so the zROC is the entire straight line with slope `1 / σ` and
intercept `μ / σ`, with each point arising from exactly one criterion.

## References

* H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
  Behavior Research Methods, Instruments, & Computers 31 (1999), pp. 141–143,
  https://doi.org/10.3758/BF03207704.
* J. J. Starns et al., "Evaluating the unequal-variance and dual-process explanations of
  zROC slopes with response time data and the diffusion model", Cognitive Psychology (2012),
  "Accuracy Models and ROCs", Fig. 1, https://pmc.ncbi.nlm.nih.gov/articles/PMC3257827/.
-/

@[expose] public section

namespace WantedExt.Biology.LinearZROCWanted

open ProbabilityTheory
open MeasureTheory
open scoped ENNReal NNReal

/-- Probability that a new item's standard normal strength exceeds criterion `c`. -/
noncomputable def falseAlarmRate (c : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioi c)

/-- Probability that an old item's strength exceeds `c`; `σ` is its standard deviation
when `σ > 0`, and the Gaussian variance parameter is `σ²`. -/
noncomputable def hitRate (μ σ c : ℝ) : ℝ :=
  (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi c)

/-- Inverse of `BerryEsseenModel.normalCDF` on `(0,1)`; values elsewhere are unspecified. -/
noncomputable def normalScore (p : ℝ) : ℝ :=
  Function.invFun BerryEsseenModel.normalCDF p

private theorem gaussianReal_pos_of_volume_ne_zero {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : volume s ≠ 0) : 0 < gaussianReal μ v s := by
  have hAC := gaussianReal_absolutelyContinuous' μ hv
  rw [pos_iff_ne_zero]
  intro h
  exact hs (hAC h)

private theorem gaussianReal_real_pos {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : volume s ≠ 0) : 0 < (gaussianReal μ v).real s := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (ne_of_gt (gaussianReal_pos_of_volume_ne_zero hv hs))
    (measure_ne_top _ _)

private theorem normalCDF_mem_Ioo (t : ℝ) : BerryEsseenModel.normalCDF t ∈ Set.Ioo 0 1 := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  unfold BerryEsseenModel.normalCDF
  rw [cdf_eq_real]
  refine ⟨?_, ?_⟩
  · exact gaussianReal_real_pos one_ne_zero (by simp [Real.volume_Iic])
  · have h := measureReal_compl (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0))
      (s := Set.Iic t) measurableSet_Iic
    rw [Set.compl_Iic, probReal_univ] at h
    have hpos : 0 < (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Ioi t) :=
      gaussianReal_real_pos one_ne_zero (by simp [Real.volume_Ioi])
    linarith

private theorem falseAlarmRate_eq (c : ℝ) :
    falseAlarmRate c = 1 - BerryEsseenModel.normalCDF c := by
  unfold falseAlarmRate BerryEsseenModel.normalCDF
  rw [cdf_eq_real]
  have h := measureReal_compl (μ := gaussianReal (0 : ℝ) (1 : ℝ≥0))
    (s := Set.Iic c) measurableSet_Iic
  rw [Set.compl_Iic, probReal_univ] at h
  exact h

private theorem falseAlarmRate_eq_neg (c : ℝ) :
    falseAlarmRate c = BerryEsseenModel.normalCDF (-c) := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hmap : (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hmap_apply : ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun x => -x)) (Set.Ioi c)
      = gaussianReal 0 1 ((fun x : ℝ => -x) ⁻¹' Set.Ioi c) :=
    Measure.map_apply (by fun_prop) measurableSet_Ioi
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi c = Set.Iio (-c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  unfold falseAlarmRate BerryEsseenModel.normalCDF
  rw [cdf_eq_real]
  simp only [measureReal_def]
  congr 1
  conv_lhs => rw [← hmap]
  rw [hmap_apply, hpre]
  exact measure_congr Iio_ae_eq_Iic

private theorem hitRate_eq (μ σ c : ℝ) (hσ : 0 < σ) :
    hitRate μ σ c = BerryEsseenModel.normalCDF ((μ - c) / σ) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσne
  have hmap : (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x => (x - μ) / σ)
      = gaussianReal 0 1 := by
    have e1 : (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x => x - μ)
        = gaussianReal (μ - μ) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := gaussianReal_map_sub_const μ
    have e2 : (gaussianReal (μ - μ) (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun y => y / σ)
        = gaussianReal 0 1 := by
      rw [gaussianReal_map_div_const]
      congr 1
      · simp
      · rw [← NNReal.coe_inj]
        simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
        exact div_self hσ2
    have hcomp : (fun x : ℝ => (x - μ) / σ)
        = (fun y => y / σ) ∘ (fun x => x - μ) := rfl
    rw [hcomp, ← Measure.map_map (g := (fun y : ℝ => y / σ))
      (f := (fun x : ℝ => x - μ)) (by fun_prop) (by fun_prop), e1, e2]
  have hmap_apply : ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x => (x - μ) / σ))
        (Set.Iic ((c - μ) / σ))
      = gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
        ((fun x : ℝ => (x - μ) / σ) ⁻¹' Set.Iic ((c - μ) / σ)) :=
    Measure.map_apply (by fun_prop) measurableSet_Iic
  have hpre : (fun x : ℝ => (x - μ) / σ) ⁻¹' Set.Iic ((c - μ) / σ) = Set.Iic c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [div_le_div_iff_of_pos_right hσ, sub_le_sub_iff_right]
  have hcdf : (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic c)
      = BerryEsseenModel.normalCDF ((c - μ) / σ) := by
    unfold BerryEsseenModel.normalCDF
    rw [cdf_eq_real]
    simp only [measureReal_def]
    congr 1
    calc gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Set.Iic c)
        = gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))
          ((fun x : ℝ => (x - μ) / σ) ⁻¹' Set.Iic ((c - μ) / σ)) := by rw [hpre]
      _ = ((gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun x => (x - μ) / σ))
          (Set.Iic ((c - μ) / σ)) := hmap_apply.symm
      _ = gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Iic ((c - μ) / σ)) := by rw [hmap]
  have hfold : hitRate μ σ c
      = (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi c) := rfl
  rw [hfold]
  have hcompl : (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi c)
      = 1 - (gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iic c) := by
    have h := measureReal_compl (μ := gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
      (s := Set.Iic c) measurableSet_Iic
    rw [Set.compl_Iic, probReal_univ] at h
    exact h
  rw [hcompl, hcdf]
  calc (1 : ℝ) - BerryEsseenModel.normalCDF ((c - μ) / σ)
      = falseAlarmRate ((c - μ) / σ) := (falseAlarmRate_eq _).symm
    _ = BerryEsseenModel.normalCDF (-((c - μ) / σ)) := falseAlarmRate_eq_neg _
    _ = BerryEsseenModel.normalCDF ((μ - c) / σ) := by
        congr 1
        field_simp
        ring

private theorem strictMono_normalCDF : StrictMono BerryEsseenModel.normalCDF := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  intro a b hab
  unfold BerryEsseenModel.normalCDF
  rw [cdf_eq_real, cdf_eq_real]
  simp only [measureReal_def]
  refine (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr ?_
  have hle : a ≤ b := le_of_lt hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (lt_irrefl a) (hx2.1.trans_le hx1)
  have hpos : (0 : ℝ≥0∞) < gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Ioc a b) := by
    refine gaussianReal_pos_of_volume_ne_zero one_ne_zero ?_
    rw [Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  have hunion : (gaussianReal (0 : ℝ) (1 : ℝ≥0)) (Set.Iic a ∪ Set.Ioc a b)
      = (gaussianReal 0 1) (Set.Iic a) + (gaussianReal 0 1) (Set.Ioc a b) :=
    measure_union hdisj measurableSet_Ioc
  rw [Set.Iic_union_Ioc_eq_Iic hle] at hunion
  rw [hunion]
  have hfin : gaussianReal (0 : ℝ) (1 : ℝ≥0) (Set.Iic a) ≠ ⊤ := measure_ne_top _ _
  simpa using ENNReal.add_lt_add_left hfin hpos

private theorem injective_normalCDF : Function.Injective BerryEsseenModel.normalCDF :=
  strictMono_normalCDF.injective

private theorem normalScore_falseAlarmRate (c : ℝ) : normalScore (falseAlarmRate c) = -c := by
  rw [falseAlarmRate_eq_neg]
  exact Function.leftInverse_invFun injective_normalCDF (-c)

private theorem normalScore_hitRate (μ σ c : ℝ) (hσ : 0 < σ) :
    normalScore (hitRate μ σ c) = (μ - c) / σ := by
  rw [hitRate_eq μ σ c hσ]
  exact Function.leftInverse_invFun injective_normalCDF ((μ - c) / σ)

private theorem normalScore_hitRate_eq (μ σ c : ℝ) (hσ : 0 < σ) :
    normalScore (hitRate μ σ c) = μ / σ + normalScore (falseAlarmRate c) / σ := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  rw [normalScore_hitRate μ σ c hσ, normalScore_falseAlarmRate]
  field_simp
  ring

private theorem bijective_normalScore_falseAlarmRate :
    Function.Bijective (fun c : ℝ => normalScore (falseAlarmRate c)) := by
  have hfun : (fun c : ℝ => normalScore (falseAlarmRate c)) = (fun c => -c) :=
    funext normalScore_falseAlarmRate
  rw [hfun]
  exact Function.Involutive.bijective (fun x => neg_neg x)

private theorem zROC_mem_iff (μ σ x y : ℝ) (hσ : 0 < σ) :
    y = μ / σ + x / σ ↔
      ∃! c : ℝ, normalScore (falseAlarmRate c) = x ∧ normalScore (hitRate μ σ c) = y := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  constructor
  · intro h
    refine ⟨-x, ⟨?_, ?_⟩, ?_⟩
    · simpa using normalScore_falseAlarmRate (-x)
    · have h2 := normalScore_hitRate μ σ (-x) hσ
      rw [h2, h]
      field_simp
      ring
    · intro c' hc'
      have h1 := normalScore_falseAlarmRate c'
      rw [hc'.1] at h1
      linarith
  · rintro ⟨c, ⟨hFx, hHx⟩, -⟩
    have h1 := normalScore_falseAlarmRate c
    have h2 := normalScore_hitRate μ σ c hσ
    rw [hFx] at h1
    rw [hHx] at h2
    rw [h2, h1]
    field_simp
    ring

/-- In the Gaussian recognition-memory model with new-item law `N(0,1)` and old-item law
`N(μ,σ²)`, every real criterion gives false-alarm and hit probabilities strictly between
zero and one, with normal scores `-c` and `(μ-c)/σ`. The zROC is the entire straight line
with slope `1/σ` and intercept `μ/σ`, and each point corresponds to exactly one criterion.
Real parameters and criteria express finiteness; `σ > 0` allows equal variances as well.

Sources: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31 (1999), pp. 141–143,
https://doi.org/10.3758/BF03207704; J. J. Starns et al., "Evaluating the unequal-variance
and dual-process explanations of zROC slopes with response time data and the diffusion
model", Cognitive Psychology (2012), "Accuracy Models and ROCs", Fig. 1,
https://pmc.ncbi.nlm.nih.gov/articles/PMC3257827/. -/
public theorem linear_zROC (μ σ : ℝ) (hσ : 0 < σ) :
    (∀ c : ℝ,
      falseAlarmRate c = 1 - BerryEsseenModel.normalCDF c ∧
      falseAlarmRate c = BerryEsseenModel.normalCDF (-c) ∧
      hitRate μ σ c = BerryEsseenModel.normalCDF ((μ - c) / σ) ∧
      falseAlarmRate c ∈ Set.Ioo 0 1 ∧
      hitRate μ σ c ∈ Set.Ioo 0 1 ∧
      normalScore (falseAlarmRate c) = -c ∧
      normalScore (hitRate μ σ c) = (μ - c) / σ ∧
      normalScore (hitRate μ σ c) = μ / σ + normalScore (falseAlarmRate c) / σ) ∧
    Function.Bijective (fun c : ℝ => normalScore (falseAlarmRate c)) ∧
    (∀ x y : ℝ,
      y = μ / σ + x / σ ↔
        ∃! c : ℝ, normalScore (falseAlarmRate c) = x ∧ normalScore (hitRate μ σ c) = y) := by
  refine ⟨?_, bijective_normalScore_falseAlarmRate, fun x y => zROC_mem_iff μ σ x y hσ⟩
  intro c
  refine ⟨falseAlarmRate_eq c, falseAlarmRate_eq_neg c, hitRate_eq μ σ c hσ, ?_, ?_,
    normalScore_falseAlarmRate c, normalScore_hitRate μ σ c hσ,
    normalScore_hitRate_eq μ σ c hσ⟩
  · rw [falseAlarmRate_eq_neg]
    exact normalCDF_mem_Ioo (-c)
  · rw [hitRate_eq μ σ c hσ]
    exact normalCDF_mem_Ioo ((μ - c) / σ)

end WantedExt.Biology.LinearZROCWanted
