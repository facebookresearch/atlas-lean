/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology NNReal

private lemma selectedTail (m t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x,(if t<x then x-m else 0) ∂gaussianReal m v)=(v:ℝ)*gaussianPDFReal m v t := by
  let p := gaussianPDFReal m v; let g := fun x => (x-m)*p x
  let : NeZero v := ⟨hv⟩; have vp : 0<(v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have der x : HasDerivAt (fun z => -(v:ℝ)*p z) (g x) x := by
    apply ((hasDerivAt_gaussianPDFReal_argument m v x).const_mul (-(v:ℝ))).congr_deriv
    dsimp only [p,g]; field_simp; ring
  have intg : Integrable g := by
    have e : Integrable (fun x : ℝ => x-m) (gaussianReal m v) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const _)
    rw [gaussianReal_of_var_ne_zero m hv] at e
    have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => gaussianPDF_lt_top (μ := m) (v := v) (x := x))).mp e
    simpa [g,p,gaussianPDF,smul_eq_mul,(gaussianPDFReal_nonneg ..),mul_comm] using h
  have lim : Tendsto p atTop (𝓝 0) := by
    have shift : Tendsto (fun x : ℝ => x-m) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-m) tendsto_id
    have lt := ((tendsto_pow_atTop (by decide : 2≠0)).comp shift).atTop_div_const
      (mul_pos two_pos vp)
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp lt
    have scale := e.const_mul (√(2*π*(v:ℝ)))⁻¹
    simpa [p,gaussianPDFReal_def,Function.comp_def,neg_div] using scale
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun x _ => der x) intg.integrableOn
    (show Tendsto (fun x => -(v:ℝ)*p x) atTop (𝓝 0) by simpa using lim.const_mul (-(v:ℝ)))
  rw [integral_gaussianReal_eq_integral_smul hv]; rw [←integral_indicator measurableSet_Ioi] at e
  convert e using 1
  · apply integral_congr_ae; filter_upwards with x; by_cases h : t<x <;>
      simp [g,p,h,Set.indicator,smul_eq_mul,mul_comm]
  · ring

/-- **Gaussian selection optimism is the sum of each variance times the expected density at its
cutoff.**
Keep each Gaussian reading only when it exceeds a finite random cutoff independent of that
reading. No joint independence across the selected terms is required. The expected sum of
retained observation errors equals the sum, over readings, of variance times expected
density at the cutoff. Every term is strictly positive for positive variance and no larger
than the variance times the peak density. Thus the selection bias is positive for every
nonempty finite panel of positive-variance readings, each independent of its own cutoff, including
comparisons to random thresholds formed from other observations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.28, p. 335, gives Gaussian integration by parts for
smooth tests. The exact optimism of selecting scores against independent random cutoffs is
proved here. -/
theorem gaussian_threshold_selection_optimism {I Ω : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : I → ℝ) (v : I → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (X T : I → Ω → ℝ) (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hT : ∀ i, Measurable (T i)) (ind : ∀ i, IndepFun (T i) (X i) P) :
    let err := fun i ω => if T i ω<X i ω then X i ω-m i else 0
    let δ := fun i => (v i : ℝ)*(∫ ω,gaussianPDFReal (m i) (v i) (T i ω) ∂P)
    (∫ ω,∑ i,err i ω ∂P)=∑ i,δ i ∧ (0<∫ ω,∑ i,err i ω ∂P) ∧ ∀ i,
      (∫ ω,err i ω ∂P)=δ i ∧ 0<δ i ∧ δ i≤(v i:ℝ)*gaussianPDFReal (m i) (v i) (m i) := by
  classical
  intro err δ
  have ix i : Integrable (X i) P := (hX i).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have ie i : Integrable (err i) P := by
    have indfun := ((ind i).hasLaw_prod ⟨(hT i).aemeasurable,rfl⟩ (hX i)).aemeasurable
    have meas : Measurable (fun z : ℝ × ℝ => if z.1<z.2 then z.2-m i else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (measurable_snd.sub_const _)
        measurable_const
    apply ((ix i).sub (integrable_const (m i))).mono
      (meas.comp_aemeasurable indfun).aestronglyMeasurable
    filter_upwards with ω; dsimp only [Function.comp_apply]; split_ifs <;> simp
  have cell i : (∫ ω,err i ω ∂P)=δ i ∧ 0<δ i ∧ δ i≤(v i:ℝ)*gaussianPDFReal (m i) (v i) (m i) := by
    let μ := P.map (T i); let ν := gaussianReal (m i) (v i); let pdf := gaussianPDFReal (m i) (v i)
    have law : HasLaw (T i) μ P := ⟨(hT i).aemeasurable,rfl⟩
    let : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (hT i).aemeasurable).mpr inferInstance
    let F := fun z : ℝ × ℝ => if z.1<z.2 then z.2-m i else 0
    have fm : Measurable F := Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (measurable_snd.sub_const _) measurable_const
    have base : Integrable (fun x : ℝ => x-m i) ν :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const _)
    have int : Integrable F (μ.prod ν) := by
      apply (base.comp_snd μ).mono fm.aestronglyMeasurable; filter_upwards with z
      dsimp only [F]; split_ifs <;> simp
    have equal : (∫ ω,err i ω ∂P)=δ i := by
      have e := ((ind i).hasLaw_prod law (hX i)).integral_comp fm.aestronglyMeasurable
      change (∫ ω,(F ∘ (fun ω => (T i ω,X i ω))) ω ∂P)=_; rw [e,integral_prod _ int]
      change (∫ t, (∫ x,(if t<x then x-m i else 0) ∂gaussianReal (m i) (v i)) ∂μ)=_
      simp_rw [selectedTail _ _ _ (hv i),integral_const_mul]
      dsimp only [δ]; congr 1
      exact (law.integral_comp (measurable_gaussianPDFReal _ _).aestronglyMeasurable).symm
    have vp : 0<(v i:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr (hv i))
    have bound x : pdf x≤pdf (m i) := by
      dsimp only [pdf]; simp only [gaussianPDFReal_def,sub_self,zero_pow (by decide : 2≠0),neg_zero,
        zero_div,exp_zero,mul_one]; apply mul_le_of_le_one_right (by positivity)
      apply exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have mm := (measurable_gaussianPDFReal (m i) (v i)).comp (hT i)
    have ig : Integrable (fun ω => pdf (T i ω)) P :=
      (integrable_const (pdf (m i))).mono' mm.aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg ..)]; exact bound _)
    have st : 0<∫ ω,pdf (T i ω) ∂P := (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω =>
      (gaussianPDFReal_pos _ _ _ (hv i)).le) ig).mpr (by simp [Function.support,
        show ∀ ω,gaussianPDFReal (m i) (v i) (T i ω)≠0
          from fun ω => (gaussianPDFReal_pos _ _ _ (hv i)).ne'])
    refine ⟨equal,mul_pos vp st,mul_le_mul_of_nonneg_left ?_ vp.le⟩
    simpa using integral_mono ig (integrable_const (pdf (m i))) (fun ω => bound (T i ω))
  have all : (∫ ω,∑ i,err i ω ∂P)=∑ i,δ i := by
    rw [integral_finsetSum _ (fun i _ => ie i)]; simp_rw [(cell _).1]
  exact ⟨all,all ▸ Finset.sum_pos (fun i _ => (cell i).2.1) Finset.univ_nonempty,cell⟩

end MathlibExt.Probability
