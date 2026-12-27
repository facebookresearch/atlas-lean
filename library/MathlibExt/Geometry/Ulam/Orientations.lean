/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Solid
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Equilibrium of the meridian solid

The deviation of a cap's first moment from half the total moment transforms linearly
under isometries. We first work in the axial plane. The limit of large slopes fixes the
transverse integration constant and gives the axial cut. Reflections give the remaining
orientations and also rule out a center of symmetry.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam.Meridian

open Set MeasureTheory Filter Topology
open EuclideanLaplacian (unitBallVolume)
open scoped Real RealInnerProductSpace Pointwise

variable {n : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin (n + 2))
local notation "Idx" => Fin (n + 2)
local notation "Iso" => Space ≃ₗᵢ[ℝ] Space

private def unit (i : Idx) : Space := EuclideanSpace.single i 1

private lemma inner_unit (x : Space) (i : Idx) : ⟪x, unit i⟫ = x i := by
  simp [unit, EuclideanSpace.inner_single_right]

private lemma unit_apply (i j : Idx) : unit i j = if j = i then 1 else 0 := by
  simp [unit, EuclideanSpace.single, PiLp.single_apply]

/-- The coordinate vector has norm one by `PiLp.norm_single`. -/
private lemma norm_unit (i : Idx) : ‖unit i‖ = 1 := by
  simp [unit, EuclideanSpace.single, PiLp.norm_single]

private lemma plane_null {v : Space} (hv : v ≠ 0) (t : ℝ) :
    ∀ᵐ x ∂volume, ⟪x, v⟫ ≠ t := by
  have h : (ℝ ∙ v)ᗮ ≠ ⊤ := by
    intro he
    have hmem : v ∈ (ℝ ∙ v)ᗮ := by rw [he]; exact Submodule.mem_top
    exact (real_inner_self_pos.mpr hv).ne'
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem)
  have h0 : ∀ᵐ x : Space ∂volume, ⟪x, v⟫ ≠ 0 := by
    have he := volume.addHaar_submodule (ℝ ∙ v)ᗮ h
    rw [ae_iff]
    simp only [ne_eq, not_not, ← Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact he
  by_cases hex : ∃ z, ⟪z, v⟫ = t
  · obtain ⟨z, rfl⟩ := hex
    filter_upwards [(measurePreserving_sub_right volume z).quasiMeasurePreserving.ae h0] with x hx
    simpa only [inner_sub_left, ne_eq, sub_eq_zero] using hx
  exact Eventually.of_forall (not_exists.mp hex)

private lemma coord_null (i : Idx) : ∀ᵐ x : Space ∂volume, x i ≠ 0 := by
  have h : unit i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_unit]; norm_num)
  simpa only [inner_unit] using plane_null h 0

private def flipCoord (i : Idx) : Iso := (ℝ ∙ unit i)ᗮ.reflection

private lemma flip_same (i : Idx) (x : Space) : flipCoord i x i = -x i := by
  rw [← inner_unit, LinearIsometryEquiv.inner_map_eq_flip, flipCoord, Submodule.reflection_symm,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right, inner_unit]

private lemma flip_other {i j : Idx} (h : j ≠ i) (x : Space) : flipCoord i x j = x j := by
  have hm : unit j ∈ (ℝ ∙ unit i)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_unit, unit_apply, ite_eq_right h]
  rw [← inner_unit, LinearIsometryEquiv.inner_map_eq_flip, flipCoord, Submodule.reflection_symm,
    Submodule.reflection_mem_subspace_eq_self hm, inner_unit]

private lemma integral_coord_zero {A : Set Space} {i : Idx} (h : flipCoord i ⁻¹' A = A) :
    (∫ x in A, x i) = 0 := by
  have he := (flipCoord i).measurePreserving.setIntegral_preimage_emb
    (flipCoord i).toMeasurableEquiv.measurableEmbedding (fun x => x i) A
  rw [h] at he
  simp_rw [flip_same, integral_neg] at he
  linarith

variable (m : Meridian n)

private lemma preserve {T : Iso} (hT : ∀ x, T x 0 = x 0) : T ⁻¹' m.solid = m.solid := by
  ext x
  simp only [mem_preimage, solid, mem_ofPred_eq, hT, T.norm_map]

private lemma flip_solid {i : Idx} (hi : (0 : Idx) ≠ i) : flipCoord i ⁻¹' m.solid = m.solid :=
  m.preserve (flip_other hi)

private lemma integrates {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f m.solid :=
  hf.continuousOn.integrableOn_compact m.compact

private lemma horizontal {f : Space → ℝ} (hf : Continuous f)
    (he : ∀ x, f (flipCoord 1 x) = f x) :
    (∫ x in m.cap 0, f x) = (∫ x in m.solid, f x) / 2 := by
  have hpre : flipCoord 1 ⁻¹' m.cap 0 =ᵐ[volume] m.solid \ m.cap 0 := by
    rw [cap, preimage_inter, m.flip_solid (by simp)]
    filter_upwards [coord_null (1 : Idx)] with x hx
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Set.mem_sdiff, line, zero_mul,
      (intercept_values m.e).1, add_zero, flip_same, neg_nonpos]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => hx (le_antisymm h.2 h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, le_of_not_ge fun h => h2 ⟨h1, h⟩⟩
  have h := (flipCoord 1).measurePreserving.setIntegral_preimage_emb
    (flipCoord 1).toMeasurableEquiv.measurableEmbedding f (m.cap 0)
  simp_rw [he] at h
  rw [setIntegral_congr_set hpre, setIntegral_sdiff (m.cap_compact 0).measurableSet
    (m.integrates hf) inter_subset_left] at h
  linarith

private def axial : Set Space := m.solid ∩ {x | 0 ≤ x 0}

private lemma axial_compact : IsCompact m.axial :=
  m.compact.inter_right (isClosed_le continuous_const (PiLp.continuous_apply _ _ _))

private lemma axial_limit {f : Space → ℝ} (hf : Continuous f) :
    Tendsto (fun s => ∫ x in m.cap s, f x) atTop (𝓝 (∫ x in m.axial, f x)) := by
  have he {s : ℝ} (hs : 3 ≤ s) : intercept m.e s = 0 := by
    have hx : cutParam s ≤ 1 / 5 := by
      rw [cutParam, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    simp [intercept, (bump_zero_near (Or.inl hx)).self_of_nhds]
  have hlim : ∀ᵐ x : Space ∂volume,
      Tendsto (fun s => (m.cap s).indicator f x) atTop (𝓝 (m.axial.indicator f x)) := by
    filter_upwards [coord_null (0 : Idx)] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h|h
    · filter_upwards [eventually_ge_atTop (3 : ℝ),
        (tendsto_id.atTop_mul_const_of_neg h).eventually_lt_atBot (x 1)] with s hs hs'
      have hne : x ∉ m.cap s := fun hmem => by
        have hle : x 1 ≤ m.line s (x 0) := hmem.2
        rw [line, he hs, add_zero] at hle
        exact not_lt_of_ge hle hs'
      rw [indicator_of_notMem hne, indicator_of_notMem (show x ∉ m.axial from
        fun hm => h.not_ge hm.2)]
    · filter_upwards [eventually_ge_atTop (3 : ℝ),
        (tendsto_id.atTop_mul_const h).eventually_ge_atTop (x 1)] with s hs hs'
      have hle : x 1 ≤ m.line s (x 0) := by rw [line, he hs, add_zero]; exact hs'
      by_cases hm : x ∈ m.solid
      · rw [indicator_of_mem (show x ∈ m.axial from ⟨hm, h.le⟩),
          indicator_of_mem (show x ∈ m.cap s from ⟨hm, hle⟩)]
      · rw [indicator_of_notMem (show x ∉ m.axial from fun he => hm he.1),
          indicator_of_notMem (show x ∉ m.cap s from fun he => hm he.1)]
  simp_rw [← integral_indicator (m.axial_compact.measurableSet),
    ← integral_indicator (m.cap_compact _).measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖m.solid.indicator f x‖)
    (Eventually.of_forall fun s => (hf.stronglyMeasurable.indicator
      (m.cap_compact s).measurableSet).aestronglyMeasurable) _
    ((m.integrates hf).integrable_indicator m.compact.measurableSet).norm hlim
  refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ m.solid
  · rw [indicator_of_mem hx]
    exact norm_indicator_le_norm_self _ _
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ m.cap s from fun h => hx h.1)]

private lemma cap_half (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (m.cap s) = volume.real m.solid / 2 := by
  have h := m.cap_difference hn s 0 0 1
  have h0 := m.horizontal (f := fun _ => 1) continuous_const (fun _ => rfl)
  rw [m.change_eq hn _ _ _ hs] at h
  simp at h h0
  linarith

private lemma axial_half (hn : 0 < n) : volume.real m.axial = volume.real m.solid / 2 := by
  have h := m.axial_limit (f := fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 0).mono fun s hs => (m.cap_half hn hs).symm))

private lemma cap_x (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in m.cap s, x 0) - (∫ x in m.solid, x 0) / 2 =
      s * momentConstant n / √(1 + s ^ 2) * unitBallVolume n := by
  have h := m.cap_difference hn s 1 0 0
  have h0 := m.horizontal (f := fun x => x 0) (PiLp.continuous_apply _ _ _)
    (flip_other (by simp : (0 : Idx) ≠ 1))
  rw [m.change_eq hn _ _ _ hs] at h
  simpa [h0] using h

private lemma cap_y (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in m.cap s, x 1) = -(momentConstant n / √(1 + s ^ 2) * unitBallVolume n) := by
  have hzero : (∫ x in m.axial, x 1) = 0 := by
    apply integral_coord_zero
    rw [axial, preimage_inter, m.flip_solid (by simp)]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, flip_other (by simp : (0 : Idx) ≠ 1)]
  have ha := m.axial_limit (f := fun x => x 1) (PiLp.continuous_apply _ _ _)
  rw [hzero] at ha
  let C := momentConstant n
  let K := unitBallVolume n
  have hdiff (t : ℝ) (ht : 0 ≤ t) :
      (∫ x in m.cap t, x 1) + C / √(1 + t ^ 2) * K = (∫ x in m.cap 0, x 1) + C * K := by
    have h := m.cap_difference hn t 0 1 0
    rw [m.change_eq hn _ _ _ ht] at h
    simp only [zero_mul, zero_sub, one_mul, zero_add, add_zero, neg_mul, neg_div] at h
    unfold C K
    linarith
  have ht : Tendsto (fun s : ℝ => √(1 + s ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide)))
  have h := ha.add ((tendsto_const_nhds (x := C)).div_atTop ht |>.mul_const K)
  have hu : (∫ x in m.cap 0, x 1) + C * K = 0 := by
    have he := tendsto_nhds_unique h (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun t ht => (hdiff t ht).symm))
    simpa using he.symm
  exact eq_neg_of_add_eq_zero_left ((hdiff s hs).trans hu)

variable (n) in
private def normal (s : ℝ) : Space := (-s) • unit 0 + unit 1

private lemma inner_normal (x : Space) (s : ℝ) : ⟪x, normal n s⟫ = x 1 - s * x 0 := by
  rw [normal, inner_add_right, real_inner_smul_right, inner_unit, inner_unit]
  ring

variable (n) in
private lemma normal_ne (s : ℝ) : normal n s ≠ 0 := by
  intro h
  have he := inner_normal (unit (1 : Idx)) s
  simp [h, unit_apply] at he

private def deviation (A : Set Space) : Space :=
  (∫ x in A, x) - (2 : ℝ)⁻¹ • ∫ x in m.solid, x

private lemma deviation_apply {A : Set Space} (hc : IsCompact A) (i : Idx) :
    m.deviation A i = (∫ x in A, x i) - (∫ x in m.solid, x i) / 2 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have h (S : Set Space) (hS : IsCompact S) :
      L (∫ x in S, x) = ∫ x in S, x i :=
    (L.integral_comp_comm (continuous_id.continuousOn.integrableOn_compact hS)).symm
  change L (_ - _) = _
  rw [map_sub, map_smul, h A hc, h _ m.compact, smul_eq_mul, inv_mul_eq_div]

private lemma cap_aligned (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    m.deviation (m.cap s) ∈ ℝ ∙ normal n s := by
  rw [Submodule.mem_span_singleton]
  refine ⟨-(momentConstant n / √(1 + s ^ 2) * unitBallVolume n), ?_⟩
  ext i
  rw [m.deviation_apply (m.cap_compact s)]
  change _ * (-s * unit (0 : Idx) i + unit 1 i) = _
  rw [unit_apply, unit_apply]
  by_cases hi : i = 0
  · subst i
    rw [m.cap_x hn hs]
    simp
    ring
  have hi' : (0 : Idx) ≠ i := Ne.symm hi
  have h0 := integral_coord_zero (m.flip_solid hi')
  by_cases hj : i = 1
  · subst i
    rw [m.cap_y hn hs, h0]
    simp
  have hc : flipCoord i ⁻¹' m.cap s = m.cap s := by
    rw [cap, preimage_inter, m.flip_solid hi']
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, flip_other (Ne.symm hj), flip_other hi']
  rw [integral_coord_zero hc, h0]
  simp [hi, hj]

private def lower (v : Space) (t : ℝ) := m.solid ∩ {x | ⟪x, v⟫ ≤ t}

private lemma lower_compact (v : Space) (t : ℝ) : IsCompact (m.lower v t) :=
  m.compact.inter_right (isClosed_le (continuous_id.inner continuous_const) continuous_const)

private lemma lower_mono (v : Space) {t u : ℝ} (h : t ≤ u) : m.lower v t ⊆ m.lower v u :=
  fun _ hx => ⟨hx.1, le_trans hx.2 h⟩

private lemma opposite {v : Space} (hv : v ≠ 0) (t : ℝ) :
    m.lower (-v) (-t) =ᵐ[volume] m.solid \ m.lower v t := by
  filter_upwards [plane_null hv t] with x hx
  simp only [lower, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, inner_neg_right, neg_le_neg_iff]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun h' => hx (le_antisymm h'.2 h)⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, le_of_not_ge fun h' => h ⟨hm, h'⟩⟩

private lemma lower_cap (s : ℝ) : m.lower (normal n s) (intercept m.e s) = m.cap s := by
  ext x
  simp only [cap, lower, mem_inter_iff, mem_ofPred_eq, inner_normal, line, sub_le_iff_le_add']

private def Balanced (v : Space) := ∃ t : ℝ,
  volume.real (m.lower v t) = volume.real m.solid / 2 ∧ m.deviation (m.lower v t) ∈ ℝ ∙ v

private lemma balanced_neg {v : Space} (hv : v ≠ 0) (h : m.Balanced v) : m.Balanced (-v) := by
  obtain ⟨t, ht, hd⟩ := h
  have hm := (m.lower_compact v t).measurableSet
  have hsub : m.lower v t ⊆ m.solid := inter_subset_left
  refine ⟨-t, ?_, ?_⟩
  · rw [measureReal_congr (m.opposite hv t), measureReal_sdiff hsub hm m.compact.measure_ne_top, ht]
    ring
  · have he : m.deviation (m.lower (-v) (-t)) = -m.deviation (m.lower v t) := by
      unfold deviation
      rw [setIntegral_congr_set (m.opposite hv t), setIntegral_sdiff (f := fun x : Space => x) hm
        (continuous_id.continuousOn.integrableOn_compact m.compact) hsub]
      module
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd
    exact Submodule.mem_span_singleton.mpr ⟨r, by rw [smul_neg, hr, he]⟩

private lemma balanced_scale {v : Space} (h : m.Balanced v) {c : ℝ} (hc : 0 < c) :
    m.Balanced (c • v) := by
  obtain ⟨t, ht, hd⟩ := h
  have he : m.lower (c • v) (c * t) = m.lower v t := by
    ext x
    simp only [lower, mem_inter_iff, mem_ofPred_eq, real_inner_smul_right,
      mul_le_mul_iff_right₀ hc]
  refine ⟨c * t, ?_⟩
  rw [he, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc.ne')]
  exact ⟨ht, hd⟩

private lemma balanced_rotate {v : Space} (h : m.Balanced v) (T : Iso) (hT : ∀ x, T x 0 = x 0) :
    m.Balanced (T v) := by
  obtain ⟨t, ht, hd⟩ := h
  have hpre : T ⁻¹' m.lower (T v) t = m.lower v t := by
    rw [lower, preimage_inter, m.preserve hT]
    ext x
    simp only [lower, mem_inter_iff, mem_preimage, mem_ofPred_eq, T.inner_map_map]
  have hi (A : Set Space) : T (∫ x in T ⁻¹' A, x) = ∫ x in A, x := by
    exact (T.toLinearIsometry.integral_comp_comm (μ := volume.restrict (T ⁻¹' A))
      (fun x => x)).symm.trans (T.measurePreserving.setIntegral_preimage_emb
        T.toMeasurableEquiv.measurableEmbedding (fun x => x) A)
  refine ⟨t, ?_, ?_⟩
  · rw [← T.measurePreserving.measureReal_preimage
      (m.lower_compact _ _).measurableSet.nullMeasurableSet, hpre, ht]
  · have h1 := hi (m.lower (T v) t)
    have h2 := hi m.solid
    rw [hpre] at h1
    rw [m.preserve hT] at h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd
    rw [Submodule.mem_span_singleton]
    refine ⟨r, ?_⟩
    rw [← map_smul, hr, deviation, map_sub, map_smul, h1, h2]
    rfl

private lemma balanced_axial (hn : 0 < n) : m.Balanced (-unit 0) := by
  have h : m.lower (-unit 0) 0 = m.axial := by
    ext x
    simp only [lower, axial, mem_inter_iff, mem_ofPred_eq, inner_neg_right, inner_unit, neg_nonpos]
  refine ⟨0, ?_⟩
  rw [h]
  refine ⟨m.axial_half hn, Submodule.mem_span_singleton.mpr ⟨-(m.deviation m.axial 0), ?_⟩⟩
  ext i
  change -(m.deviation m.axial 0) * (-unit (0 : Idx) i) = _
  rw [unit_apply]
  by_cases h : i = 0
  · subst i; simp
  have h' := Ne.symm h
  have he : flipCoord i ⁻¹' m.axial = m.axial := by
    rw [axial, preimage_inter, m.flip_solid h']
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, flip_other h']
  rw [m.deviation_apply m.axial_compact i, integral_coord_zero he,
    integral_coord_zero (m.flip_solid h')]
  simp [h]

private lemma balanced_nonpos (hn : 0 < n) {v : Space} (hv : v ≠ 0) (h0 : v 0 ≤ 0) :
    m.Balanced v := by
  let w := v - v 0 • unit 0
  have hw0 : w 0 = 0 := by
    change v 0 - v 0 * unit (0 : Idx) 0 = 0
    simp [unit_apply]
  by_cases hw : w = 0
  · have he := sub_eq_zero.mp hw
    have ha : v 0 ≠ 0 := fun h => hv (by simpa [h] using he)
    have hb := m.balanced_scale (m.balanced_axial hn) (neg_pos.mpr (lt_of_le_of_ne h0 ha))
    rwa [neg_smul, smul_neg, neg_neg, ← he] at hb
  let c := ‖w‖
  have hc : 0 < c := norm_pos_iff.mpr hw
  let s := -(v 0) / c
  have hs : 0 ≤ s := div_nonneg (neg_nonneg.mpr h0) hc.le
  have hnorm : ‖c • unit (1 : Idx)‖ = ‖w‖ := by
    rw [norm_smul, norm_unit, mul_one, Real.norm_eq_abs, abs_of_pos hc]
  let T : Iso := (ℝ ∙ (c • unit 1 - w))ᗮ.reflection
  have hT : T (c • unit 1) = w := Submodule.reflection_sub hnorm
  have hfix : T (unit 0) = unit 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
      real_inner_smul_left, inner_unit, inner_unit, unit_apply, hw0]
    simp
  have ht (x : Space) : T x 0 = x 0 := by
    rw [← inner_unit, ← hfix, T.inner_map_map, inner_unit]
  have he : T (c • normal n s) = v := by
    rw [normal, smul_add, ← mul_smul, map_add, map_smul, hfix, hT]
    have he : c * -s = v 0 := by unfold s; field_simp
    rw [he]
    exact add_sub_cancel _ _
  have hb : m.Balanced (normal n s) :=
    ⟨intercept m.e s, by rw [m.lower_cap]; exact ⟨m.cap_half hn hs, m.cap_aligned hn hs⟩⟩
  exact he ▸ m.balanced_rotate (m.balanced_scale hb hc) T ht

private lemma balanced (hn : 0 < n) {v : Space} (hv : v ≠ 0) : m.Balanced v := by
  rcases le_total (v 0) 0 with h|h
  · exact m.balanced_nonpos hn hv h
  · simpa using m.balanced_neg (neg_ne_zero.mpr hv)
      (m.balanced_nonpos hn (neg_ne_zero.mpr hv) (neg_nonpos.mpr h))

private lemma equal_cuts {v : Space} {t u : ℝ}
    (he : volume.real (m.lower v t) = volume.real (m.lower v u)) :
    m.lower v t =ᵐ[volume] m.lower v u := by
  have h1 := m.lower_compact v t
  have h2 := m.lower_compact v u
  have h := (measureReal_eq_measureReal_iff h1.measure_ne_top h2.measure_ne_top).mp he
  rcases le_total t u with htu|hut
  · exact ae_eq_of_subset_of_measure_ge (m.lower_mono v htu) h.ge
      h1.measurableSet.nullMeasurableSet h2.measure_ne_top
  · exact (ae_eq_of_subset_of_measure_ge (m.lower_mono v hut) h.le
      h2.measurableSet.nullMeasurableSet h1.measure_ne_top).symm

/-- In positive transverse dimension, for every nonzero normal and every level cutting
half the volume, the two centers of mass differ by a multiple of the normal. -/
theorem equilibrium (hn : 0 < n) {v : Space} (hv : v ≠ 0) {t : ℝ}
    (ht : volume.real (m.solid ∩ {x | ⟪x, v⟫ ≤ t}) = volume.real m.solid / 2) :
    (⨍ x in m.solid, x) - (⨍ x in m.solid ∩ {x | ⟪x, v⟫ ≤ t}, x) ∈ ℝ ∙ v := by
  obtain ⟨u, hu, hbal⟩ := m.balanced hn hv
  have htu := m.equal_cuts (v := v) (t := t) (ht.trans hu.symm)
  change (⨍ x in m.solid, x) - (⨍ x in m.lower v t, x) ∈ ℝ ∙ v
  have ht' : volume.real (m.lower v t) = volume.real m.solid / 2 := ht
  rw [setAverage_eq, setAverage_eq, ht', setIntegral_congr_set htu]
  have he : (volume.real m.solid)⁻¹ • (∫ x in m.solid, x) -
      (volume.real m.solid / 2)⁻¹ • (∫ x in m.lower v u, x) =
      (-(2 * (volume.real m.solid)⁻¹)) • m.deviation (m.lower v u) := by
    rw [deviation, inv_div, div_eq_mul_inv]
    module
  rw [he]
  exact Submodule.smul_mem _ _ hbal

private lemma center_interior {p : Space} (h : ∀ x, x ∈ m.solid ↔ p + p - x ∈ m.solid) :
    p ∈ interior m.solid := by
  have hz := interior_subset m.zero_inside
  have hp : p + p ∈ m.solid := by simpa using (h 0).mp hz
  by_cases he : (0 : Space) = p + p
  · have h2 : (2 : ℝ) • p = 0 := by rw [two_smul, ← he]
    rw [(smul_eq_zero.mp h2).resolve_left (by norm_num)]
    exact m.zero_inside
  have hmid := m.strictly_convex hz hp he (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rwa [show (1 / 2 : ℝ) • (0 : Space) + (1 / 2 : ℝ) • (p + p) = p by module] at hmid

private lemma slab_ne {p v : Space} (hp : p ∈ interior m.solid) {t u : ℝ}
    (ht : t < ⟪p, v⟫) (hu : ⟪p, v⟫ < u) :
    volume.real (m.lower v t) ≠ volume.real (m.lower v u) := by
  intro he
  have hnull : volume (m.lower v u \ m.lower v t) = 0 := by
    have hne : volume (m.lower v u \ m.lower v t) ≠ ⊤ :=
      ne_top_of_le_ne_top (m.lower_compact v u).measure_ne_top (measure_mono sdiff_subset)
    rw [← measureReal_eq_zero_iff hne, measureReal_sdiff (m.lower_mono v (ht.trans hu).le)
      (m.lower_compact v t).measurableSet (m.lower_compact v u).measure_ne_top, he, sub_self]
  have hpos : 0 < volume (m.lower v u \ m.lower v t) := by
    apply volume.measure_pos_of_mem_nhds (x := p)
    have hc : Continuous (fun x => ⟪x, v⟫) := continuous_id.inner continuous_const
    filter_upwards [mem_interior_iff_mem_nhds.mp hp,
      hc.continuousAt.eventually (Ioo_mem_nhds ht hu)] with x hx h
    exact ⟨⟨hx, h.2.le⟩, fun hx' => h.1.not_ge hx'.2⟩
  exact hpos.ne' hnull

private lemma center_cut {p v : Space} (hv : v ≠ 0)
    (hs : ∀ x, x ∈ m.solid ↔ p + p - x ∈ m.solid) {t : ℝ}
    (ht : volume.real (m.lower v t) = volume.real m.solid / 2) : ⟪p, v⟫ = t := by
  let r (x : Space) := p + p - x
  have hr : MeasurePreserving r volume volume := by
    have h := (measurePreserving_add_left volume (p + p)).comp
      (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
    simpa [r, Function.comp_def, sub_eq_add_neg] using h
  let u := ⟪p, v⟫ + ⟪p, v⟫ - t
  have he : r ⁻¹' m.lower (-v) (-t) = m.lower v u := by
    ext x
    simp only [lower, mem_preimage, mem_inter_iff, mem_ofPred_eq, r, ← hs x, inner_neg_right,
      neg_le_neg_iff, inner_sub_left, inner_add_left]
    exact and_congr_right fun _ => by unfold u; constructor <;> intro h <;> linarith
  have h : volume.real (m.lower v t) = volume.real (m.lower v u) := by
    rw [← he, hr.measureReal_preimage (m.lower_compact _ _).measurableSet.nullMeasurableSet,
      measureReal_congr (m.opposite hv t), measureReal_sdiff
        (show m.lower v t ⊆ m.solid from inter_subset_left)
        (m.lower_compact v t).measurableSet m.compact.measure_ne_top, ht]
    ring
  have hp := m.center_interior hs
  rcases lt_trichotomy ⟪p, v⟫ t with hlt|heq|hgt
  · exact (m.slab_ne hp (show u < ⟪p, v⟫ by unfold u; linarith) hlt h.symm).elim
  · exact heq
  · exact (m.slab_ne hp hgt (show ⟪p, v⟫ < u by unfold u; linarith) h).elim

/-- With positive transverse dimension, no translate of the solid is origin-symmetric. -/
theorem not_symmetric (hn : 0 < n) : ¬∃ p, m.solid - {p} = -(m.solid - {p}) := by
  rintro ⟨p, hp⟩
  have hs (x : Space) (hx : x ∈ m.solid) : p + p - x ∈ m.solid := by
    have h : x - p ∈ m.solid - {p} := mem_sub.mpr ⟨x, hx, p, rfl, rfl⟩
    rw [hp, Set.mem_neg, Set.sub_singleton] at h
    obtain ⟨y, hy, hxy⟩ := h
    have he : p + p - x = y := by
      rw [show y = -(x - p) + p from sub_eq_iff_eq_add.mp hxy]
      abel
    exact he.symm ▸ hy
  have hsym (x : Space) : x ∈ m.solid ↔ p + p - x ∈ m.solid :=
    ⟨hs x, fun h => by simpa using hs _ h⟩
  have he (s : ℝ) (hs : 0 ≤ s) : p 1 - s * p 0 = intercept m.e s := by
    rw [← inner_normal]
    apply m.center_cut (normal_ne n s) hsym
    rw [m.lower_cap]
    exact m.cap_half hn hs
  obtain ⟨h0, h3, h2⟩ := intercept_values m.e
  have h1 := he 0 le_rfl
  have h4 := he 3 (by norm_num)
  have ha : p 1 = 0 := by linarith
  have hb : p 0 = 0 := by linarith
  have hc := he (√2) (by positivity)
  rw [ha, hb, h2, mul_zero, sub_zero] at hc
  exact m.positive.ne hc

end MathlibExt.Geometry.UlamWanted.Ulam.Meridian
