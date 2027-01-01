/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarMap
public import MathlibExt.Analysis.Complex.ValueDistribution.TentInequality

import Mathlib.Tactic.Linarith

/-!
# Energies of subharmonic star maps

Integrals over a cylinder of the squared distances of a subharmonic star map between points of a
coordinate line are bounded by the integrals of the squares of the weak partial derivatives of the
height.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology Function

namespace ValueDistribution

attribute [local instance] isFiniteMeasure_cylinder

/-- The cylinder `[-R, R] × [0, 2π]` (one period). -/
noncomputable def rect (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 (2 * π)

theorem measurableSet_rect (R : ℝ) : MeasurableSet (rect R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem rect_subset_cylinder (R : ℝ) : rect R ⊆ cylinder R :=
  prod_mono_right (Icc_subset_Icc_right (by linarith [pi_pos]))

theorem isFiniteMeasure_rect (R : ℝ) : IsFiniteMeasure (volume.restrict (rect R)) :=
  isFiniteMeasure_of_le _ (Measure.restrict_mono_set volume (rect_subset_cylinder R))

attribute [local instance] isFiniteMeasure_rect

theorem volume_restrict_rect (R : ℝ) : volume.restrict (rect R) =
    (volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc 0 (2 * π))) := by
  rw [Measure.prod_restrict]
  rfl

-- Translation in the first variable, for integrals against a function supported well inside the
-- interval.
theorem setIntegral_rect_shift_fst {R H : ℝ} {χ : ℝ → ℝ} (hχ : ∀ s, R - H < |s| → χ s = 0)
    (F : ℝ × ℝ → ℝ) {x : ℝ} (hx : |x| ≤ H) :
    ∫ p in rect R, χ p.1 * F (p.1 + x, p.2) = ∫ p in rect R, χ (p.1 - x) * F p := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + x, p.2)
  have hT : MeasurePreserving T :=
    (measurePreserving_add_right volume x).prod (MeasurePreserving.id volume)
  have hTe : MeasurableEmbedding T :=
    ((MeasurableEquiv.addRight x).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have h1 : ∫ p in rect R, χ p.1 * F (p.1 + x, p.2) =
      ∫ p in T '' rect R, χ (p.1 - x) * F p := by
    have h2 := hT.setIntegral_preimage_emb hTe (fun p ↦ χ (p.1 - x) * F p) (T '' rect R)
    rw [preimage_image_eq _ hTe.injective] at h2
    rw [← h2]
    simp [T]
  have hx' := abs_le.1 hx
  rw [h1, ← integral_indicator (hTe.measurableSet_image.2 (measurableSet_rect R)),
    ← integral_indicator (measurableSet_rect R)]
  congr 1
  ext p
  by_cases h0 : χ (p.1 - x) = 0
  · simp only [indicator, h0, zero_mul, ite_self]
  · have h2 : |p.1 - x| ≤ R - H := by
      by_contra! h3
      exact h0 (hχ _ h3)
    have h3 := abs_le.1 h2
    have h4 : p ∈ T '' rect R ↔ p ∈ rect R := by
      constructor
      · rintro ⟨q, hq, rfl⟩
        simp only [T, add_sub_cancel_right] at h3
        exact ⟨⟨by simp only [T]; linarith, by simp only [T]; linarith⟩, hq.2⟩
      · intro hp
        exact ⟨(p.1 - x, p.2), ⟨⟨by simp only; linarith, by simp only; linarith⟩, hp.2⟩,
          by simp [T]⟩
    by_cases h5 : p ∈ rect R
    · rw [indicator_of_mem (h4.2 h5), indicator_of_mem h5]
    · rw [indicator_of_notMem (fun h ↦ h5 (h4.1 h)), indicator_of_notMem h5]

-- Translation in the second variable, for integrals of functions that are periodic almost
-- everywhere.
theorem setIntegral_rect_shift_snd {R : ℝ} {χ : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hF : Integrable (fun p ↦ χ p.1 * F p) (volume.restrict (cylinder R)))
    (hper : ∀ᵐ p ∂volume.restrict (rect R), F (p.1, p.2 + 2 * π) = F p) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 2 * π) :
    ∫ p in rect R, χ p.1 * F (p.1, p.2 + t) = ∫ p in rect R, χ p.1 * F p := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + t)
  have hT : MeasurePreserving T := measurePreserving_add_period t
  have hTe : MeasurableEmbedding T :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight t)).measurableEmbedding
  have hTr : T '' rect R ⊆ cylinder R := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.1, by simp only [T]; linarith [hp.2.1], by simp only [T]; linarith [hp.2.2]⟩
  have hF' : IntegrableOn (fun p ↦ χ p.1 * F p) (cylinder R) := hF
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ χ p.1 * F (p.1, p.2 + t)) (volume.restrict (rect R)) :=
    (hT.integrableOn_image hTe).1 (hF'.mono_set hTr)
  have hi2 : Integrable (fun p : ℝ × ℝ ↦ χ p.1 * F p) (volume.restrict (rect R)) :=
    hF'.mono_set (rect_subset_cylinder R)
  have hs : ∀ᵐ s ∂volume.restrict (Icc (-R) R),
      Integrable (fun θ ↦ χ s * F (s, θ)) (volume.restrict (Icc 0 (4 * π))) := by
    have h1 := hF
    rw [volume_restrict_cylinder] at h1
    exact h1.prod_right_ae
  rw [volume_restrict_rect] at hper hi1 hi2
  rw [volume_restrict_rect, integral_prod _ hi1, integral_prod _ hi2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hper, hs] with s h1 h2
  set f : ℝ → ℝ := fun θ ↦ χ s * F (s, θ) with hf
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * π) :
      IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (show IntegrableOn f (Icc 0 (4 * π)) volume from h2).mono_set (Icc_subset_Icc ha hb)
  have e1 : ∫ θ in Icc 0 (2 * π), χ s * F (s, θ + t) = ∫ θ in t..2 * π + t, f θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2π.le,
      intervalIntegral.integral_comp_add_right (fun θ ↦ f θ) t, zero_add]
  have e2 : ∫ θ in Icc 0 (2 * π), χ s * F (s, θ) = ∫ θ in 0..2 * π, f θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2π.le]
  have e3 : ∫ θ in 2 * π..2 * π + t, f θ = ∫ θ in 0..t, f θ := by
    have h3 : ∫ θ in 0..t, f (θ + 2 * π) = ∫ θ in 2 * π..2 * π + t, f θ := by
      rw [intervalIntegral.integral_comp_add_right (fun θ ↦ f θ) (2 * π), zero_add, add_comm t]
    rw [← h3, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae ?_
    have h4 : volume.restrict (Ioc 0 t) ≤ volume.restrict (Icc 0 (2 * π)) :=
      Measure.restrict_mono_set _ fun θ hθ ↦ ⟨hθ.1.le, hθ.2.trans ht'⟩
    filter_upwards [ae_mono h4 h1] with θ hθ
    simp only [hf, hθ]
  rw [e1, e2, ← intervalIntegral.integral_add_adjacent_intervals
    (hint ht ht' (by linarith)) (hint h2π.le (by linarith) (by linarith)), e3, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl ht (by linarith))
      (hint ht ht' (by linarith))]

-- Integration of a pointwise bound by an integral over an interval, with an interchange of
-- integrals.
theorem integral_mul_le_of_ae_le {μ : Measure (ℝ × ℝ)} [SFinite μ] {χ : ℝ → ℝ} {D : ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hD : Integrable (fun p ↦ χ p.1 * D p) μ)
    (hle : ∀ᵐ p ∂μ, χ p.1 * D p ≤ χ p.1 * (x * ∫ r in 0..x, G p r))
    (hint : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ χ z.1.1 * G z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 x)))) :
    ∫ p, χ p.1 * D p ∂μ ≤ x * ∫ r in 0..x, ∫ p, χ p.1 * G p r ∂μ := by
  have h1 : ∫ r in 0..x, ∫ p, χ p.1 * G p r ∂μ = ∫ p, (∫ r in 0..x, χ p.1 * G p r) ∂μ := by
    simp only [intervalIntegral.integral_of_le hx]
    exact (integral_integral_swap (f := fun p r ↦ χ p.1 * G p r) hint).symm
  rw [h1, ← integral_const_mul]
  refine integral_mono_ae hD ?_ ?_
  · refine Integrable.const_mul ?_ _
    simp only [intervalIntegral.integral_of_le hx]
    exact hint.integral_prod_left
  · filter_upwards [hle] with p hp
    refine hp.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    ring

namespace IsSubharmonicStarMap

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

theorem abs_pairing_le (h : IsSubharmonicStarMap u v) (p q : ℝ × ℝ) :
    |pairing u v p q| ≤ v p * v q :=
  (h.isStarPoint p).abs_starPairing_le (h.isStarPoint q)

theorem distSq_eq (u : B → ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) :
    distSq u v p q = v p ^ 2 + v q ^ 2 - 2 * pairing u v p q := rfl

theorem distSq_nonneg (h : IsSubharmonicStarMap u v) (p q : ℝ × ℝ) : 0 ≤ distSq u v p q :=
  (h.isStarPoint p).starDistSq_nonneg (h.isStarPoint q)

theorem height_nonneg (h : IsSubharmonicStarMap u v) (p : ℝ × ℝ) : 0 ≤ v p :=
  (h.isStarPoint p).nonneg

theorem pairing_periodic_right (h : IsSubharmonicStarMap u v) (p : ℝ × ℝ) (s θ : ℝ) :
    pairing u v p (s, θ + 2 * π) = pairing u v p (s, θ) := by
  simp only [pairing, h.periodic_height, h.periodic_coord]

theorem pairing_periodic_left (h : IsSubharmonicStarMap u v) (q : ℝ × ℝ) (s θ : ℝ) :
    pairing u v (s, θ + 2 * π) q = pairing u v (s, θ) q := by
  simp only [pairing, h.periodic_height, h.periodic_coord]

theorem distSq_periodic_right (h : IsSubharmonicStarMap u v) (p : ℝ × ℝ) (s θ : ℝ) :
    distSq u v p (s, θ + 2 * π) = distSq u v p (s, θ) := by
  simp only [distSq_eq, h.pairing_periodic_right, h.periodic_height]

theorem distSq_periodic_left (h : IsSubharmonicStarMap u v) (q : ℝ × ℝ) (s θ : ℝ) :
    distSq u v (s, θ + 2 * π) q = distSq u v (s, θ) q := by
  simp only [distSq_eq, h.pairing_periodic_left, h.periodic_height]

-- Bounded measurable functions of the images of two points are integrable on cylinders.
theorem integrable_mul_pairing [Countable B] (h : IsSubharmonicStarMap u v) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {R S : ℝ} {a b : ℝ × ℝ → ℝ × ℝ} (ha : Measurable a) (hb : Measurable b)
    (haS : ∀ p ∈ cylinder R, |(a p).1| ≤ S) (hbS : ∀ p ∈ cylinder R, |(b p).1| ≤ S) :
    Integrable (fun p ↦ χ p.1 * pairing u v (a p) (b p)) (volume.restrict (cylinder R)) := by
  obtain ⟨M, hM⟩ := h.bounded S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hχ.continuousOn
  refine Integrable.of_bound (C := C * (M * M)) ?_ ?_
  · exact ((hχ.measurable.comp measurable_fst).mul
      (h.measurable_pairing.comp (ha.prodMk hb))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder R)] with p hp
    have h1 := h.abs_pairing_le (a p) (b p)
    have h2 := (le_abs_self _).trans (hM (a p).1 (a p).2 (haS p hp))
    have h3 := (le_abs_self _).trans (hM (b p).1 (b p).2 (hbS p hp))
    have h4 := h.height_nonneg (a p)
    have h5 := h.height_nonneg (b p)
    rw [norm_mul]
    refine mul_le_mul (hC p.1 hp.1) (h1.trans (mul_le_mul h2 h3 h5 (h4.trans h2)))
      (norm_nonneg _) ((norm_nonneg _).trans (hC p.1 hp.1))

theorem integrable_mul_sq (h : IsSubharmonicStarMap u v) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {R S : ℝ} {a : ℝ × ℝ → ℝ × ℝ} (ha : Measurable a)
    (haS : ∀ p ∈ cylinder R, |(a p).1| ≤ S) :
    Integrable (fun p ↦ χ p.1 * v (a p) ^ 2) (volume.restrict (cylinder R)) := by
  obtain ⟨M, hM⟩ := h.bounded S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hχ.continuousOn
  refine Integrable.of_bound (C := C * M ^ 2) ?_ ?_
  · exact ((hχ.measurable.comp measurable_fst).mul
      ((h.measurable_height.comp ha).pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_cylinder R)] with p hp
    have h2 := hM (a p).1 (a p).2 (haS p hp)
    rw [norm_mul, norm_pow, Real.norm_eq_abs (v (a p))]
    exact mul_le_mul (hC p.1 hp.1) (pow_le_pow_left₀ (abs_nonneg _) h2 2)
      (by positivity) ((norm_nonneg _).trans (hC p.1 hp.1))

theorem integrable_mul_distSq [Countable B] (h : IsSubharmonicStarMap u v) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {R S : ℝ} {a b : ℝ × ℝ → ℝ × ℝ} (ha : Measurable a) (hb : Measurable b)
    (haS : ∀ p ∈ cylinder R, |(a p).1| ≤ S) (hbS : ∀ p ∈ cylinder R, |(b p).1| ≤ S) :
    Integrable (fun p ↦ χ p.1 * distSq u v (a p) (b p)) (volume.restrict (cylinder R)) := by
  refine (((h.integrable_mul_sq hχ ha haS).add (h.integrable_mul_sq hχ hb hbS)).sub
    ((h.integrable_mul_pairing hχ ha hb haS hbS).const_mul 2)).congr
    (Eventually.of_forall fun p ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply, distSq_eq]
  ring

-- **Energy in the second variable.**
theorem setIntegral_mul_distSq_snd_le [Countable B] (h : IsSubharmonicStarMap u v) {R : ℝ}
    (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2 * π) :
    ∫ p in rect R, χ p.1 * distSq u v p (p.1, p.2 + t) ≤
      t ^ 2 * ∫ p in rect R, χ p.1 * gθ p ^ 2 := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hχ.continuousOn
  have hi : Integrable (fun p ↦ χ p.1 * gθ p ^ 2) (volume.restrict (cylinder R)) := by
    refine hg.memLp_snd.integrable_sq.bdd_mul (c := C) (hχ.comp continuous_fst).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder R)] with p hp
    exact hC p.1 hp.1
  have hper : ∀ᵐ p ∂volume.restrict (rect R), gθ (p.1, p.2 + 2 * π) ^ 2 = gθ p ^ 2 := by
    filter_upwards [hg.periodic_snd] with p hp
    rw [hp]
  have hshift (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ∫ p in rect R, χ p.1 * gθ (p.1, p.2 + r) ^ 2 = ∫ p in rect R, χ p.1 * gθ p ^ 2 :=
    setIntegral_rect_shift_snd (F := fun p ↦ gθ p ^ 2) hi hper hr.1.le (hr.2.trans ht')
  have hle := h.ae_distSq_snd_le hR hg ht
  have hle' : ∀ᵐ p ∂volume.restrict (rect R), χ p.1 * distSq u v p (p.1, p.2 + t) ≤
      χ p.1 * (t * ∫ r in 0..t, gθ (p.1, p.2 + r) ^ 2) := by
    have h1 : volume.restrict (rect R) ≤
        volume.restrict (Icc (-R) R ×ˢ Icc 0 (4 * π - t)) :=
      Measure.restrict_mono_set _ (prod_mono_right (Icc_subset_Icc_right (by linarith)))
    filter_upwards [ae_mono h1 hle] with p hp
    exact mul_le_mul_of_nonneg_left hp (hχ0 _)
  have hshifti (r : ℝ) (hr : r ∈ Ioc 0 t) :
      Integrable (fun p ↦ χ p.1 * gθ (p.1, p.2 + r) ^ 2) (volume.restrict (rect R)) := by
    have hT : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + r)) := measurePreserving_add_period r
    have hTe : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1, p.2 + r)) :=
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight r)).measurableEmbedding
    have hTr : (fun p : ℝ × ℝ ↦ (p.1, p.2 + r)) '' rect R ⊆ cylinder R := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp.1, by simp only; linarith [hp.2.1, hr.1], by simp only; linarith [hp.2.2, hr.2]⟩
    exact (hT.integrableOn_image hTe).1
      ((show IntegrableOn (fun p ↦ χ p.1 * gθ p ^ 2) (cylinder R) volume from hi).mono_set hTr)
  have hjoint : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ χ z.1.1 * gθ (z.1.1, z.1.2 + z.2) ^ 2)
      ((volume.restrict (rect R)).prod (volume.restrict (Ioc 0 t))) := by
    have hm : StronglyMeasurable fun z : (ℝ × ℝ) × ℝ ↦ χ z.1.1 * gθ (z.1.1, z.1.2 + z.2) ^ 2 :=
      (hχ.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_fst)).mul
        ((hg.stronglyMeasurable_snd.comp_measurable (g := fun z : (ℝ × ℝ) × ℝ ↦
          (z.1.1, z.1.2 + z.2)) (by fun_prop)).pow 2)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hshifti r hr
    · refine (integrable_const (∫ p in rect R, χ p.1 * gθ p ^ 2)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [← hshift r hr]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp only
      rw [Real.norm_of_nonneg (mul_nonneg (hχ0 _) (sq_nonneg _))]
  have hDi : Integrable (fun p ↦ χ p.1 * distSq u v p (p.1, p.2 + t)) (volume.restrict (rect R)) :=
    (h.integrable_mul_distSq hχ (a := fun p ↦ p) (b := fun p ↦ (p.1, p.2 + t)) (S := R)
      measurable_id (by fun_prop) (fun p hp ↦ abs_le.2 hp.1)
      (fun p hp ↦ abs_le.2 hp.1)).mono_measure hres
  refine (integral_mul_le_of_ae_le ht hDi hle' hjoint).trans (le_of_eq ?_)
  have e1 : ∫ r in 0..t, ∫ p in rect R, χ p.1 * gθ (p.1, p.2 + r) ^ 2 =
      ∫ _ in 0..t, ∫ p in rect R, χ p.1 * gθ p ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc hshift
  rw [e1, intervalIntegral.integral_const, smul_eq_mul]
  ring

-- **Energy in the first variable.**
theorem setIntegral_mul_distSq_fst_le [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ}
    (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {x : ℝ}
    (hx : 0 ≤ x) (hxH : x ≤ H) :
    ∫ p in rect R, χ p.1 * distSq u v p (p.1 + x, p.2) ≤
      x * ∫ r in 0..x, ∫ p in rect R, χ (p.1 - r) * gs p ^ 2 := by
  have hres := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ)) (rect_subset_cylinder R)
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, ‖χ s‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(R - H)) (b := R - H)).exists_bound_of_continuousOn
      hχ.continuousOn
    refine ⟨max C 0, fun s ↦ ?_⟩
    by_cases hs : |s| ≤ R - H
    · exact (hC s (abs_le.1 hs)).trans (le_max_left _ _)
    · rw [hχs s (not_le.1 hs), norm_zero]
      exact le_max_right _ _
  have hgi : Integrable (fun p ↦ gs p ^ 2) (volume.restrict (rect R)) :=
    hg.memLp_fst.integrable_sq.mono_measure hres
  have hχr (r : ℝ) : Continuous fun s ↦ χ (s - r) := hχ.comp (by fun_prop)
  have hi (r : ℝ) : Integrable (fun p ↦ χ (p.1 - r) * gs p ^ 2) (volume.restrict (rect R)) :=
    hgi.bdd_mul (c := C) ((hχr r).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hC _)
  have habs {r : ℝ} (hr : r ∈ Ioc 0 x) : |r| ≤ H := by
    rw [abs_of_pos hr.1]
    exact hr.2.trans hxH
  have hshift (r : ℝ) (hr : r ∈ Ioc 0 x) :
      ∫ p in rect R, χ p.1 * gs (p.1 + r, p.2) ^ 2 = ∫ p in rect R, χ (p.1 - r) * gs p ^ 2 :=
    setIntegral_rect_shift_fst hχs (fun p ↦ gs p ^ 2) (habs hr)
  have hshifti (r : ℝ) (hr : r ∈ Ioc 0 x) :
      Integrable (fun p ↦ χ p.1 * gs (p.1 + r, p.2) ^ 2) (volume.restrict (rect R)) := by
    have hT : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + r, p.2)) :=
      (measurePreserving_add_right volume r).prod (MeasurePreserving.id volume)
    have hTe : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1 + r, p.2)) :=
      ((MeasurableEquiv.addRight r).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
    have h1 : IntegrableOn (fun p ↦ χ (p.1 - r) * gs p ^ 2)
        ((fun p : ℝ × ℝ ↦ (p.1 + r, p.2)) '' rect R) := by
      refine IntegrableOn.of_forall_sdiff_eq_zero (s := rect R) (hi r)
        (hTe.measurableSet_image.2 (measurableSet_rect R)) ?_
      rintro _ ⟨⟨p, hp, rfl⟩, hp'⟩
      have h2 : R - H < |p.1| := by
        by_contra! h3
        refine hp' ⟨⟨?_, ?_⟩, hp.2⟩
        · simp only
          linarith [(abs_le.1 h3).1, hr.1, hr.2]
        · simp only
          linarith [(abs_le.1 h3).2, hr.1, hr.2]
      simp only [add_sub_cancel_right, hχs _ h2, zero_mul]
    have h2 := (hT.integrableOn_image hTe).1 h1
    refine h2.congr (Eventually.of_forall fun p ↦ ?_)
    simp
  have hle := (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1
    (h.ae_distSq_fst_le hR hg hx)
  have hle' : ∀ᵐ p ∂volume.restrict (rect R), χ p.1 * distSq u v p (p.1 + x, p.2) ≤
      χ p.1 * (x * ∫ r in 0..x, gs (p.1 + r, p.2) ^ 2) := by
    filter_upwards [ae_restrict_of_ae hle, ae_restrict_mem (measurableSet_rect R)] with p hp hpR
    rcases eq_or_ne (χ p.1) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hp ⟨⟨hpR.1.1, ?_⟩, ?_⟩) (hχ0 _)
      · by_contra! h1
        refine h0 (hχs _ ?_)
        have := le_abs_self p.1
        linarith
      · exact (rect_subset_cylinder R hpR).2
  have hJm : StronglyMeasurable fun r ↦ ∫ p in rect R, χ (p.1 - r) * gs p ^ 2 := by
    have h1 : StronglyMeasurable fun z : ℝ × (ℝ × ℝ) ↦ χ (z.2.1 - z.1) * gs z.2 ^ 2 :=
      (hχ.stronglyMeasurable.comp_measurable (g := fun z : ℝ × (ℝ × ℝ) ↦ z.2.1 - z.1)
        (by fun_prop)).mul ((hg.stronglyMeasurable_fst.comp_measurable measurable_snd).pow 2)
    exact h1.integral_prod_right'
  have hjoint : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ χ z.1.1 * gs (z.1.1 + z.2, z.1.2) ^ 2)
      ((volume.restrict (rect R)).prod (volume.restrict (Ioc 0 x))) := by
    have hm : StronglyMeasurable fun z : (ℝ × ℝ) × ℝ ↦ χ z.1.1 * gs (z.1.1 + z.2, z.1.2) ^ 2 :=
      (hχ.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_fst)).mul
        ((hg.stronglyMeasurable_fst.comp_measurable (g := fun z : (ℝ × ℝ) × ℝ ↦
          (z.1.1 + z.2, z.1.2)) (by fun_prop)).pow 2)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hshifti r hr
    · have h1 : Integrable (fun r ↦ ∫ p in rect R, χ (p.1 - r) * gs p ^ 2)
          (volume.restrict (Ioc 0 x)) := by
        refine Integrable.of_bound hJm.aestronglyMeasurable (C * ∫ p in rect R, gs p ^ 2)
          (Eventually.of_forall fun r ↦ ?_)
        rw [← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans (integral_mono (hi r).norm
          (hgi.const_mul C) fun p ↦ ?_)
        simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [← hshift r hr]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp only
      rw [Real.norm_of_nonneg (mul_nonneg (hχ0 _) (sq_nonneg _))]
  have hDi : Integrable (fun p ↦ χ p.1 * distSq u v p (p.1 + x, p.2)) (volume.restrict (rect R)) :=
    (h.integrable_mul_distSq hχ (a := fun p ↦ p) (b := fun p ↦ (p.1 + x, p.2)) (S := R + x)
      measurable_id (by fun_prop)
      (fun p hp ↦ (abs_le.2 hp.1).trans (by linarith))
      (fun p hp ↦ by
        have := (abs_add_le p.1 x).trans (add_le_add (abs_le.2 hp.1) (abs_of_nonneg hx).le)
        exact this)).mono_measure hres
  refine (integral_mul_le_of_ae_le hx hDi hle' hjoint).trans (le_of_eq ?_)
  congr 1
  rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  exact setIntegral_congr_fun measurableSet_Ioc hshift

-- **Energy in the first variable**, backwards.
theorem setIntegral_mul_distSq_fst_sub_le [Countable B] (h : IsSubharmonicStarMap u v) {R H : ℝ}
    (hR : 0 < R) {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ0 : ∀ s, 0 ≤ χ s) (hχs : ∀ s, R - H < |s| → χ s = 0) {x : ℝ}
    (hx : 0 ≤ x) (hxH : 2 * x ≤ H) :
    ∫ p in rect R, χ p.1 * distSq u v p (p.1 - x, p.2) ≤
      x * ∫ r in 0..x, ∫ p in rect R, χ (p.1 + r) * gs p ^ 2 := by
  have h1 := setIntegral_rect_shift_fst (R := R) (H := H) hχs
    (fun p ↦ distSq u v (p.1 + x, p.2) p) (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; linarith)
  simp only [neg_add_cancel_right, sub_neg_eq_add] at h1
  have h2 : ∫ p in rect R, χ p.1 * distSq u v p (p.1 - x, p.2) =
      ∫ p in rect R, χ (p.1 + x) * distSq u v p (p.1 + x, p.2) := by
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    simp only
    rw [distSq, starDistSq_comm]
    rfl
  rw [h2]
  have h3 := h.setIntegral_mul_distSq_fst_le (H := H - x) hR hg (χ := fun s ↦ χ (s + x))
    (hχ.comp (by fun_prop)) (fun s ↦ hχ0 _) (fun s hs ↦ hχs _ ?_) hx (by linarith)
  · refine h3.trans (le_of_eq ?_)
    congr 1
    have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
      (fun r ↦ ∫ p in rect R, χ (p.1 + r) * gs p ^ 2) x
    rw [sub_self, sub_zero] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only
    congr 2
    ring
  · have := abs_sub_abs_le_abs_sub s (-x)
    rw [abs_neg, abs_of_nonneg hx, sub_neg_eq_add] at this
    linarith

end IsSubharmonicStarMap

end ValueDistribution
