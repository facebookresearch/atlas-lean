/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.TreeGrassFire.Flow
import MathlibExt.Probability.Process.JumpFlow.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Null sets of the tree–grass model

The competition flow and the fires pull Lebesgue null sets of the density space `(0,1]^2` back to
null sets, and the competition flow is a translation in suitable coordinates.

## Main results

* `Params.quasiMeasurePreserving_savannaFlow`, `Params.quasiMeasurePreserving_jump`: the competition
  flow at nonnegative times and the fire jump map are nonsingular.
* `Params.exists_translation_coordinates`: coordinates in which the competition flow is a
  translation at unit speed.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TreeGrassFireWanted

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### Null sets under maps of skew-product form -/

/-- A map of the line with a differentiable left inverse pulls null sets back to null sets. -/
private lemma volume_inter_preimage_eq_zero {A N : Set ℝ} {f θ : ℝ → ℝ} (hN : volume N = 0)
    (hθ : ∀ x ∈ A, DifferentiableAt ℝ θ (f x)) (hinv : ∀ x ∈ A, θ (f x) = x) :
    volume (A ∩ f ⁻¹' N) = 0 := by
  have h1 : A ∩ f ⁻¹' N ⊆ θ '' (N ∩ {y | DifferentiableAt ℝ θ y}) := fun x hx =>
    ⟨f x, ⟨hx.2, hθ x hx.1⟩, hinv x hx.1⟩
  exact measure_mono_null h1 (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun y hy => hy.2.differentiableWithinAt) (measure_mono_null inter_subset_left hN))

/-- A map `(w, g) ↦ (f w, h w g)` of the plane pulls null sets back to null sets on `A ×ˢ B` if `f`
does on `A` and each `h w` does on `B`. -/
private lemma volume_restrict_preimage_skew_eq_zero {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {f : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hm : Measurable fun z : ℝ × ℝ => (f z.1, h z.1 z.2))
    (hf : ∀ N, volume N = 0 → volume (A ∩ f ⁻¹' N) = 0)
    (hh : ∀ w ∈ A, ∀ N, volume N = 0 → volume (B ∩ h w ⁻¹' N) = 0) {N : Set (ℝ × ℝ)}
    (hNm : MeasurableSet N) (hN : volume N = 0) :
    volume.restrict (A ×ˢ B) ((fun z : ℝ × ℝ => (f z.1, h z.1 z.2)) ⁻¹' N) = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hNm] at hN
  have h1 : ∀ᵐ w : ℝ, w ∉ A ∩ f ⁻¹' {x | volume (Prod.mk x ⁻¹' N) ≠ 0} :=
    measure_eq_zero_iff_ae_notMem.1 (hf _ hN)
  rw [Measure.restrict_apply (hm hNm), Measure.volume_eq_prod,
    Measure.measure_prod_null ((hm hNm).inter (hA.prod hB))]
  filter_upwards [h1] with w hw
  by_cases hwA : w ∈ A
  · have h2 : volume (Prod.mk (f w) ⁻¹' N) = 0 := by
      by_contra h3
      exact hw ⟨hwA, h3⟩
    refine measure_mono_null (fun g hg => ?_) (hh w hwA _ h2)
    exact ⟨hg.2.2, hg.1⟩
  · have h2 : Prod.mk w ⁻¹' ((fun z : ℝ × ℝ => (f z.1, h z.1 z.2)) ⁻¹' N ∩ A ×ˢ B) = ∅ := by
      ext g
      simp [hwA]
    rw [h2]
    simp

/-! ### Measurability -/

lemma measurableSet_stateSpace : MeasurableSet stateSpace :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurableSet_densitySpace : MeasurableSet densitySpace :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma densitySpace_subset_stateSpace : densitySpace ⊆ stateSpace :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private lemma densityMeasure_eq :
    densityMeasure = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  rw [densityMeasure, densitySpace, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma ae_densityMeasure_mem : ∀ᵐ z ∂densityMeasure, z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
  rw [densityMeasure_eq]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)

lemma ae_densityMeasure_mem_stateSpace : ∀ᵐ z ∂densityMeasure, z ∈ stateSpace :=
  ae_densityMeasure_mem.mono fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

namespace Params

variable (p : Params)

private lemma measurable_treeDen : Measurable fun q : ℝ × ℝ => p.treeDen q.1 q.2 := by
  unfold treeDen
  fun_prop

private lemma measurable_tree : Measurable fun q : ℝ × ℝ => p.tree q.1 q.2 := by
  have := p.measurable_treeDen
  unfold tree
  fun_prop

private lemma measurable_grassFactor : Measurable fun q : ℝ × ℝ => p.grassFactor q.1 q.2 := by
  unfold grassFactor
  exact (by fun_prop : Measurable fun q : ℝ × ℝ => Real.exp (p.rg * q.1)).mul
    (p.measurable_treeDen.pow_const _)

private lemma measurable_grassIntegral : Measurable fun q : ℝ × ℝ => p.grassIntegral q.1 q.2 :=
  intervalIntegral.measurable_primitive p.measurable_grassFactor

lemma measurable_savannaFlow : Measurable (Function.uncurry p.savannaFlow) := by
  have h1 : Measurable fun q : ℝ × (ℝ × ℝ) => p.tree q.1 q.2.1 :=
    p.measurable_tree.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable fun q : ℝ × (ℝ × ℝ) => p.grassFactor q.1 q.2.1 :=
    p.measurable_grassFactor.comp (measurable_fst.prodMk measurable_snd.fst)
  have h3 : Measurable fun q : ℝ × (ℝ × ℝ) => p.grassIntegral q.1 q.2.1 :=
    p.measurable_grassIntegral.comp (measurable_fst.prodMk measurable_snd.fst)
  have h4 : Measurable fun q : ℝ × (ℝ × ℝ) => p.grass q.1 q.2.1 q.2.2 := by
    unfold grass
    fun_prop
  exact Measurable.ite (measurable_snd measurableSet_stateSpace) (h1.prodMk h4) measurable_snd

lemma measurable_jump : Measurable p.jump := by
  unfold jump
  fun_prop

/-! ### Nonsingularity -/

private lemma tree_pos (t : ℝ) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) : 0 < p.tree t w :=
  div_pos (mul_pos hw.1 (Real.exp_pos _)) (p.treeDen_pos t (Ioc_subset_Icc_self hw))

private lemma savannaFlow_mem_densitySpace {t : ℝ} (ht : 0 ≤ t) {z : ℝ × ℝ}
    (hz : z ∈ densitySpace) : p.savannaFlow t z ∈ densitySpace := by
  have hz' := densitySpace_subset_stateSpace hz
  rw [p.savannaFlow_of_mem t hz']
  exact ⟨⟨p.tree_pos t hz.1, (p.tree_mem t hz'.1).2⟩,
    ⟨p.grass_pos ht hz'.1 hz.2.1, (p.grass_mem ht hz'.1 hz'.2).2⟩⟩

lemma jump_mem_stateSpace {z : ℝ × ℝ} (hz : z ∈ stateSpace) : p.jump z ∈ stateSpace := by
  have h1 := p.Mw_mem
  have h2 := p.Mg_mem
  refine ⟨⟨mul_nonneg (by linarith) hz.1.1, ?_⟩, ⟨mul_nonneg (by linarith) hz.2.1, ?_⟩⟩
  · exact (mul_le_of_le_one_left hz.1.1 (by linarith)).trans hz.1.2
  · exact (mul_le_of_le_one_left hz.2.1 (by linarith)).trans hz.2.2

private lemma jump_mem_densitySpace {z : ℝ × ℝ} (hz : z ∈ densitySpace) :
    p.jump z ∈ densitySpace := by
  have h := p.jump_mem_stateSpace (densitySpace_subset_stateSpace hz)
  exact ⟨⟨mul_pos (by linarith [p.Mw_mem.2]) hz.1.1, h.1.2⟩,
    ⟨mul_pos (by linarith [p.Mg_mem.2]) hz.2.1, h.2.2⟩⟩

private lemma quasiMeasurePreserving_of_mapsTo {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f)
    (hmaps : ∀ z ∈ densitySpace, f z ∈ densitySpace)
    (hnull : ∀ N, MeasurableSet N → volume N = 0 → densityMeasure (f ⁻¹' N) = 0) :
    QuasiMeasurePreserving f densityMeasure densityMeasure := by
  refine ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_⟩
  rw [densityMeasure, Measure.restrict_apply hN] at hN0
  have h1 := hnull _ (hN.inter measurableSet_densitySpace) hN0
  rw [densityMeasure, Measure.restrict_apply (hf (hN.inter measurableSet_densitySpace))] at h1
  rw [Measure.map_apply hf hN, densityMeasure, Measure.restrict_apply (hf hN)]
  refine measure_mono_null ?_ h1
  intro z hz
  exact ⟨⟨hz.1, hmaps z hz.2⟩, hz.2⟩

/-- **Nonsingularity of the fires.** The fire jump map pulls null sets of the reference measure on
`(0,1]^2` back to null sets. -/
theorem quasiMeasurePreserving_jump :
    QuasiMeasurePreserving p.jump densityMeasure densityMeasure := by
  have h1 : (1 - p.Mw) ≠ 0 := by linarith [p.Mw_mem.2]
  have h2 : (1 - p.Mg) ≠ 0 := by linarith [p.Mg_mem.2]
  refine quasiMeasurePreserving_of_mapsTo p.measurable_jump
    (fun z hz => p.jump_mem_densitySpace hz) fun N hN hN0 => ?_
  refine volume_restrict_preimage_skew_eq_zero (f := fun w => (1 - p.Mw) * w)
    (h := fun _ g => (1 - p.Mg) * g) measurableSet_Ioc measurableSet_Ioc p.measurable_jump
    (fun N hN => ?_) (fun w _ N hN => ?_) hN hN0
  · exact volume_inter_preimage_eq_zero (θ := fun y => y / (1 - p.Mw)) hN
      (fun x _ => by fun_prop) fun x _ => mul_div_cancel_left₀ x h1
  · exact volume_inter_preimage_eq_zero (θ := fun y => y / (1 - p.Mg)) hN
      (fun x _ => by fun_prop) fun x _ => mul_div_cancel_left₀ x h2

private lemma grass_inv {t : ℝ} (ht : 0 ≤ t) {w g : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hg : 0 ≤ g) :
    p.grassFactor t w - p.rg * p.grassIntegral t w * p.grass t w g =
      p.grassFactor t w / (1 + p.rg * g * p.grassIntegral t w) := by
  have h := (p.grassDen_pos ht hw hg).ne'
  rw [eq_div_iff h, grass, sub_mul, mul_assoc (p.rg * p.grassIntegral t w), div_mul_cancel₀ _ h]
  ring

/-- **Nonsingularity of the competition flow.** At each time `t ≥ 0`, the competition flow pulls
null sets of the reference measure on `(0,1]^2` back to null sets. -/
theorem quasiMeasurePreserving_savannaFlow {t : ℝ} (ht : 0 ≤ t) :
    QuasiMeasurePreserving (p.savannaFlow t) densityMeasure densityMeasure := by
  have hm : Measurable (p.savannaFlow t) := p.measurable_savannaFlow.comp measurable_prodMk_left
  have h1 : Measurable fun z : ℝ × ℝ => p.tree t z.1 :=
    p.measurable_tree.comp (measurable_const.prodMk measurable_fst)
  have h2 : Measurable fun z : ℝ × ℝ => p.grass t z.1 z.2 := by
    have h3 : Measurable fun z : ℝ × ℝ => p.grassFactor t z.1 :=
      p.measurable_grassFactor.comp (measurable_const.prodMk measurable_fst)
    have h4 : Measurable fun z : ℝ × ℝ => p.grassIntegral t z.1 :=
      p.measurable_grassIntegral.comp (measurable_const.prodMk measurable_fst)
    unfold grass
    fun_prop
  refine quasiMeasurePreserving_of_mapsTo hm
    (fun z hz => p.savannaFlow_mem_densitySpace ht hz) fun N hN hN0 => ?_
  have h3 := volume_restrict_preimage_skew_eq_zero (A := Ioc 0 1) (B := Ioc 0 1)
    (f := p.tree t) (h := p.grass t) measurableSet_Ioc measurableSet_Ioc (h1.prodMk h2)
    (fun N hN => ?_) (fun w hw N hN => ?_) hN hN0
  · rw [densityMeasure, Measure.restrict_apply (hm hN)]
    rw [Measure.restrict_apply ((h1.prodMk h2) hN)] at h3
    refine measure_mono_null ?_ h3
    intro z hz
    refine ⟨?_, hz.2⟩
    have h4 := hz.1
    rw [mem_preimage, p.savannaFlow_of_mem t (densitySpace_subset_stateSpace hz.2)] at h4
    exact h4
  · refine volume_inter_preimage_eq_zero (θ := p.tree (-t)) hN (fun w hw => ?_) fun w hw => ?_
    · have h4 := (p.treeDen_pos (-t) (p.tree_mem t (Ioc_subset_Icc_self hw))).ne'
      unfold tree treeDen at *
      fun_prop (disch := exact h4)
    · rw [← p.tree_add (-t) t (Ioc_subset_Icc_self hw), neg_add_cancel, tree_zero]
  · have hw' := Ioc_subset_Icc_self hw
    have hF := p.grassFactor_pos t hw'
    refine volume_inter_preimage_eq_zero
      (θ := fun y => y / (p.grassFactor t w - p.rg * p.grassIntegral t w * y)) hN
      (fun g hg => ?_) fun g hg => ?_
    · have h4 : p.grassFactor t w - p.rg * p.grassIntegral t w * p.grass t w g ≠ 0 := by
        rw [p.grass_inv ht hw' hg.1.le]
        exact (div_pos hF (p.grassDen_pos ht hw' hg.1.le)).ne'
      fun_prop (disch := exact h4)
    · rw [p.grass_inv ht hw' hg.1.le, grass,
        div_div_div_cancel_right₀ (p.grassDen_pos ht hw' hg.1.le).ne',
        mul_div_cancel_right₀ _ hF.ne']

/-! ### Coordinates in which the flow is a translation -/

/-- The time that the logistic equation needs to grow from `1/2` to `w`. -/
private noncomputable def treeAge (w : ℝ) : ℝ := Real.log (w / (1 - w)) / p.rw

/-- The tree age and the value of `1 / g` when the orbit of `(w, g)` is moved to the tree biomass
`1/2`. -/
private noncomputable def coord (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.treeAge z.1, (1 / z.2 + p.rg * p.grassIntegral (-p.treeAge z.1) z.1) /
    p.grassFactor (-p.treeAge z.1) z.1)

/-- The tree biomass at age `x`. -/
private noncomputable def treeOfAge (x : ℝ) : ℝ := Real.exp (p.rw * x) / (1 + Real.exp (p.rw * x))

/-- The inverse of `coord`. -/
private noncomputable def coordInv (q : ℝ × ℝ) : ℝ × ℝ :=
  (p.treeOfAge q.1, 1 / (q.2 * p.grassFactor (-q.1) (p.treeOfAge q.1) -
    p.rg * p.grassIntegral (-q.1) (p.treeOfAge q.1)))

private lemma treeOfAge_treeAge {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    p.treeOfAge (p.treeAge w) = w := by
  have h : 1 - w ≠ 0 := by linarith [hw.2]
  have h1 : Real.exp (p.rw * p.treeAge w) = w / (1 - w) := by
    rw [treeAge, mul_div_cancel₀ _ p.rw_pos.ne', Real.exp_log (div_pos hw.1 (by linarith [hw.2]))]
  rw [treeOfAge, h1]
  field_simp
  ring

private lemma coordInv_coord {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    p.coordInv (p.coord z) = z := by
  have h1 := (p.grassFactor_pos (-p.treeAge z.1) (Ioo_subset_Icc_self hz.1)).ne'
  ext
  · exact p.treeOfAge_treeAge hz.1
  · simp only [coordInv, coord]
    rw [p.treeOfAge_treeAge hz.1, div_mul_cancel₀ _ h1, add_sub_cancel_right, one_div_one_div]

private lemma measurable_treeAge : Measurable p.treeAge := by
  unfold treeAge
  fun_prop

private lemma measurable_coord : Measurable p.coord := by
  have h1 := p.measurable_treeAge
  have h2 : Measurable fun z : ℝ × ℝ => p.grassFactor (-p.treeAge z.1) z.1 :=
    p.measurable_grassFactor.comp ((h1.comp measurable_fst).neg.prodMk measurable_fst)
  have h3 : Measurable fun z : ℝ × ℝ => p.grassIntegral (-p.treeAge z.1) z.1 :=
    p.measurable_grassIntegral.comp ((h1.comp measurable_fst).neg.prodMk measurable_fst)
  unfold coord
  fun_prop

private lemma measurable_coordInv : Measurable p.coordInv := by
  have h1 : Measurable p.treeOfAge := by
    unfold treeOfAge
    fun_prop
  have h2 : Measurable fun q : ℝ × ℝ => p.grassFactor (-q.1) (p.treeOfAge q.1) :=
    p.measurable_grassFactor.comp (measurable_fst.neg.prodMk (h1.comp measurable_fst))
  have h3 : Measurable fun q : ℝ × ℝ => p.grassIntegral (-q.1) (p.treeOfAge q.1) :=
    p.measurable_grassIntegral.comp (measurable_fst.neg.prodMk (h1.comp measurable_fst))
  unfold coordInv
  fun_prop

private lemma treeAge_tree (t : ℝ) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    p.treeAge (p.tree t w) = p.treeAge w + t := by
  have hw' := Ioo_subset_Icc_self hw
  have h1 : 1 - w ≠ 0 := by linarith [hw.2]
  have h2 := (p.treeDen_pos t hw').ne'
  have h3 := p.rw_pos.ne'
  have h4 : p.tree t w / (1 - p.tree t w) = w / (1 - w) * Real.exp (p.rw * t) := by
    rw [p.one_sub_tree t hw', tree]
    field_simp
  rw [treeAge, h4, Real.log_mul (div_pos hw.1 (by linarith [hw.2])).ne' (Real.exp_pos _).ne',
    Real.log_exp, treeAge]
  field_simp

private lemma coord_savannaFlow {t : ℝ} (ht : 0 ≤ t) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    p.coord (p.savannaFlow t z) = p.coord z + t • ((1 : ℝ), (0 : ℝ)) := by
  have hw := Ioo_subset_Icc_self hz.1
  rw [p.savannaFlow_of_mem t ⟨hw, Ioc_subset_Icc_self hz.2⟩]
  ext
  · simp [coord, p.treeAge_tree t hz.1]
  · simp only [coord, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    have h1 := (p.grassFactor_pos t hw).ne'
    have h2 := (p.grassDen_pos ht hw hz.2.1.le).ne'
    have h3 := hz.2.1.ne'
    have h4 := p.grassFactor_add (-(p.treeAge z.1 + t)) t hw
    have h5 := p.grassIntegral_add (-(p.treeAge z.1 + t)) t hw
    rw [show -(p.treeAge z.1 + t) + t = -p.treeAge z.1 by ring] at h4 h5
    have h6 := (p.grassFactor_pos (-(p.treeAge z.1 + t)) (p.tree_mem t hw)).ne'
    rw [p.treeAge_tree t hz.1, h4, h5, grass]
    field_simp
    ring

private lemma map_coord_absolutelyContinuous : densityMeasure.map p.coord ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply p.measurable_coord hN, densityMeasure_eq]
  refine volume_restrict_preimage_skew_eq_zero (f := p.treeAge)
    (h := fun w g => (1 / g + p.rg * p.grassIntegral (-p.treeAge w) w) /
      p.grassFactor (-p.treeAge w) w) measurableSet_Ioo measurableSet_Ioc p.measurable_coord
    (fun N hN => ?_) (fun w hw N hN => ?_) hN hN0
  · refine volume_inter_preimage_eq_zero (θ := p.treeOfAge) hN (fun w _ => ?_)
      fun w hw => p.treeOfAge_treeAge hw
    have h1 : 1 + Real.exp (p.rw * p.treeAge w) ≠ 0 := by positivity
    unfold treeOfAge
    fun_prop (disch := exact h1)
  · have h1 := (p.grassFactor_pos (-p.treeAge w) (Ioo_subset_Icc_self hw)).ne'
    refine volume_inter_preimage_eq_zero (θ := fun y => 1 / (y * p.grassFactor (-p.treeAge w) w -
      p.rg * p.grassIntegral (-p.treeAge w) w)) hN (fun g hg => ?_) fun g hg => ?_
    · have h2 : (1 / g + p.rg * p.grassIntegral (-p.treeAge w) w) /
          p.grassFactor (-p.treeAge w) w * p.grassFactor (-p.treeAge w) w -
          p.rg * p.grassIntegral (-p.treeAge w) w ≠ 0 := by
        rw [div_mul_cancel₀ _ h1, add_sub_cancel_right]
        exact one_div_ne_zero hg.1.ne'
      fun_prop (disch := exact h2)
    · rw [div_mul_cancel₀ _ h1, add_sub_cancel_right, one_div_one_div]

/-- **Translation coordinates for the competition flow.** There is a measurable map `Ψ` of the
plane, with a measurable left inverse `Θ` off a null set of the reference measure on `(0,1]^2`, that
carries this measure to an absolutely continuous measure and, at each time `t ≥ 0` and off a null
set, the competition flow to the translation `(x, y) ↦ (x + t, y)`. -/
theorem exists_translation_coordinates : ∃ Ψ Θ : ℝ × ℝ → ℝ × ℝ, Measurable Ψ ∧ Measurable Θ ∧
    densityMeasure.map Ψ ≪ volume ∧ (∀ᵐ z ∂densityMeasure, Θ (Ψ z) = z) ∧
    ∀ t, 0 ≤ t → ∀ᵐ z ∂densityMeasure, Ψ (p.savannaFlow t z) = Ψ z + t • ((1 : ℝ), (0 : ℝ)) :=
  ⟨p.coord, p.coordInv, p.measurable_coord, p.measurable_coordInv,
    p.map_coord_absolutelyContinuous, ae_densityMeasure_mem.mono fun _ hz => p.coordInv_coord hz,
    fun _ ht => ae_densityMeasure_mem.mono fun _ hz => p.coord_savannaFlow ht hz⟩

end Params

end WantedExt.Biology.Ecology.TreeGrassFireWanted
