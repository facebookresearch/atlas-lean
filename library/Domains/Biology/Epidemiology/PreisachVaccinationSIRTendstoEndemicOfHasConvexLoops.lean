/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIRDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LiminfLimsup
import MathlibExt.Analysis.ODE.ComparisonBounds

/-!
# Global convergence for convex, narrow Preisach loops

* `tendsto_endemic_of_hasConvexLoops` proves endemic convergence and rules out nonconstant
  periodic solutions under the narrow-loop condition.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

open Set Filter MeasureTheory Metric
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR

section Helpers

private def triangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {α | a < α.1 ∧ α.1 < α.2 ∧ α.2 < b}

private def downSet (a b x : ℝ) : Set (ℝ × ℝ) :=
  {α | a < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < b}

private def gapSet (a b x : ℝ) : Set (ℝ × ℝ) :=
  {α | a < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < b}

private lemma measurableSet_triangle (a b : ℝ) : MeasurableSet (triangle a b) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private lemma triangle_subset_plane {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    triangle a b ⊆ plane :=
  fun _ h => ⟨ha.trans h.1.le, h.2.1, h.2.2.le.trans hb⟩

private lemma volume_box (a b : ℝ) :
    volume (Icc a b ×ˢ Icc a b) = ENNReal.ofReal (b - a) * ENNReal.ofReal (b - a) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]

private lemma volume_ne_top_of_subset_box {s : Set (ℝ × ℝ)} {a b : ℝ}
    (hs : s ⊆ Icc a b ×ˢ Icc a b) : volume s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono hs)
  rw [volume_box]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma volume_plane_finite : volume plane ≠ ⊤ :=
  volume_ne_top_of_subset_box (a := 0) (b := 1)
    fun _ h => ⟨⟨h.1, h.2.1.le.trans h.2.2⟩, ⟨h.1.trans h.2.1.le, h.2.2⟩⟩

private lemma qMax_pos (P : Params) : 0 < P.qMax := by
  have h : ((0 : ℝ), (1 / 2 : ℝ)) ∈ plane := by norm_num [plane]
  exact (P.q_pos _ h).trans_le (P.q_le _ h)

private lemma integrableOn_of_bounded (P : Params) {f : ℝ × ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict plane))
    (hbound : ∀ α ∈ plane, |f α| ≤ P.qMax) : IntegrableOn f plane := by
  let : IsFiniteMeasure (volume.restrict plane) := isFiniteMeasure_restrict.2 volume_plane_finite
  refine (integrable_const P.qMax).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_plane] with α hα
  simpa only [Real.norm_eq_abs] using hbound α hα

private lemma integrableOn_q (P : Params) : IntegrableOn P.q plane :=
  integrableOn_of_bounded P P.measurable_q.aemeasurable fun α hα => by
    rw [abs_of_pos (P.q_pos α hα)]
    exact P.q_le α hα

private lemma mass_mono (P : Params) {s t : Set (ℝ × ℝ)} (ht : MeasurableSet t)
    (htp : t ⊆ plane) (hst : s ⊆ t) : ∫ α in s, P.q α ≤ ∫ α in t, P.q α := by
  refine setIntegral_mono_set ((integrableOn_q P).mono_set htp) ?_ (ae_of_all _ hst)
  filter_upwards [ae_restrict_mem ht] with α hα
  exact (P.q_pos α (htp hα)).le

private lemma mass_le_box (P : Params) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hsp : s ⊆ plane) {a b : ℝ} (hab : a ≤ b) (hbox : s ⊆ Icc a b ×ˢ Icc a b) :
    ∫ α in s, P.q α ≤ P.qMax * (b - a) ^ 2 := by
  have hf := volume_ne_top_of_subset_box hbox
  have hboxf := volume_ne_top_of_subset_box (s := Icc a b ×ˢ Icc a b) Subset.rfl
  have hle : ∫ α in s, P.q α ≤ ∫ _ in s, P.qMax := by
    refine integral_mono_ae ((integrableOn_q P).mono_set hsp) (integrableOn_const hf) ?_
    filter_upwards [ae_restrict_mem hs] with α hα
    exact P.q_le α (hsp hα)
  rw [setIntegral_const, smul_eq_mul] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_right (measureReal_mono hbox hboxf)
    (qMax_pos P).le).trans_eq ?_)
  rw [measureReal_def, volume_box, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  ring

private lemma triangle_subset_box (a b : ℝ) : triangle a b ⊆ Icc a b ×ˢ Icc a b :=
  fun _ h => ⟨⟨h.1.le, (h.2.1.trans h.2.2).le⟩, ⟨(h.1.trans h.2.1).le, h.2.2.le⟩⟩

private lemma gap_subset_triangle (a b x : ℝ) : gapSet a b x ⊆ triangle a b :=
  fun _ h => ⟨h.1, h.2.1.trans h.2.2.1, h.2.2.2⟩

private lemma gap_le_loopWidth (P : Params) {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    ∫ α in gapSet a b x, P.q α ≤ loopWidth P.q * (b - a) := by
  have hmass : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ x : ℝ,
      ∫ α in gapSet a b x, P.q α ≤ P.qMax * (b - a) ^ 2 := by
    intro a b ha hab hb x
    exact (mass_mono P (measurableSet_triangle a b) (triangle_subset_plane ha hb)
      (gap_subset_triangle a b x)).trans
      (mass_le_box P (measurableSet_triangle a b) (triangle_subset_plane ha hb) hab.le
        (triangle_subset_box a b))
  let p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1} := ⟨(a, b), ha, hab, hb⟩
  have hinner : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (⨆ y : Icc a b, ∫ α in gapSet a b y, P.q α) ≤ P.qMax * (b - a) ^ 2 := by
    intro a b ha hab hb
    have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
    exact ciSup_le fun y => hmass a b ha hab hb y
  have houter : (⨆ y : Icc a b, ∫ α in gapSet a b y, P.q α) / (b - a) ≤ loopWidth P.q := by
    change _ ≤ ⨆ r : {r : ℝ × ℝ // 0 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ 1},
      (⨆ y : Icc r.1.1 r.1.2, ∫ α in gapSet r.1.1 r.1.2 y, P.q α) / (r.1.2 - r.1.1)
    refine le_ciSup (f := fun r : {r : ℝ × ℝ // 0 ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ 1} =>
      (⨆ y : Icc r.1.1 r.1.2, ∫ α in gapSet r.1.1 r.1.2 y, P.q α) / (r.1.2 - r.1.1))
      ⟨P.qMax, ?_⟩ p
    rintro _ ⟨r, rfl⟩
    rw [div_le_iff₀ (sub_pos.2 r.2.2.1)]
    refine (hinner _ _ r.2.1 r.2.2.1 r.2.2.2).trans ?_
    have hw : r.1.2 - r.1.1 ≤ 1 := sub_le_self _ r.2.1 |>.trans r.2.2.2
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (qMax_pos P).le hw)
      (sub_nonneg.2 r.2.2.1.le)
  apply (div_le_iff₀ (sub_pos.2 hab)).1
  refine (div_le_div_of_nonneg_right ?_ (sub_nonneg.2 hab.le)).trans houter
  refine le_ciSup (f := fun y : Icc a b => ∫ α in gapSet a b y, P.q α)
    ⟨P.qMax * (b - a) ^ 2, ?_⟩ ⟨x, hx⟩
  rintro _ ⟨y, rfl⟩
  exact hmass a b ha hab hb y

private lemma ae_snd_ne (x : ℝ) : ∀ᵐ α : ℝ × ℝ ∂volume, α.2 ≠ x := by
  rw [ae_iff]
  change volume ({α : ℝ × ℝ | ¬α.2 ≠ x}) = 0
  have he : {α : ℝ × ℝ | ¬α.2 ≠ x} = univ ×ˢ {x} := by ext α; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma ae_fst_ne (x : ℝ) : ∀ᵐ α : ℝ × ℝ ∂volume, α.1 ≠ x := by
  rw [ae_iff]
  change volume ({α : ℝ × ℝ | ¬α.1 ≠ x}) = 0
  have he : {α : ℝ × ℝ | ¬α.1 ≠ x} = {x} ×ˢ univ := by ext α; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma downSet_mass (P : Params) {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ≤ b) :
    ∫ α in downSet a b x, P.q α =
      (∫ α in triangle a x, P.q α) + ∫ α in gapSet a b x, P.q α := by
  have he : downSet a b x =ᵐ[volume] triangle a x ∪ gapSet a b x := by
    filter_upwards [ae_snd_ne x] with α hα
    change (a < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < b) ↔
      (a < α.1 ∧ α.1 < α.2 ∧ α.2 < x) ∨ (a < α.1 ∧ α.1 < x ∧ x < α.2 ∧ α.2 < b)
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rcases lt_or_gt_of_ne hα with h | h
      · exact Or.inl ⟨h₁, h₃, h⟩
      · exact Or.inr ⟨h₁, h₂, h, h₄⟩
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄⟩)
      · exact ⟨h₁, h₂.trans h₃, h₂, h₃.trans_le hx⟩
      · exact ⟨h₁, h₂, h₂.trans h₃, h₄⟩
  rw [setIntegral_congr_set he, setIntegral_union]
  · exact Set.disjoint_left.2 fun α ht hg =>
      (show α.2 < x from ht.2.2).not_gt hg.2.2.1
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)))
  · exact (integrableOn_q P).mono_set (triangle_subset_plane ha (hx.trans hb))
  · exact (integrableOn_q P).mono_set
      ((gap_subset_triangle a b x).trans (triangle_subset_plane ha hb))

-- Concavity bounds the triangle's mass by comparing the descending branch to its chord.
private lemma mass_le_of_narrow (P : Params) (hconv : HasConvexLoops P.q) {K θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hM : P.qMax * θ ≤ K / 2)
    (hwidth : loopWidth P.q ≤ θ * (K / 2)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : ∫ α in triangle a b, P.q α ≤ K * (b - a) := by
  rcases hab.lt_or_eq with hab | rfl
  · let x := (1 - θ) * a + θ * b
    have hw := sub_pos.2 hab
    have hw₁ : b - a ≤ 1 := (sub_le_self _ ha).trans hb
    have hx : x - a = θ * (b - a) := by dsimp [x]; ring
    have hax : a ≤ x := sub_nonneg.1 (hx ▸ mul_nonneg hθ₀.le hw.le)
    have hxb : x ≤ b := by
      have := mul_le_of_le_one_left hw.le hθ₁
      linarith
    have hcc := (hconv a b ha hab hb).2.2 (x := a) (y := b)
      ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ (sub_nonneg.2 hθ₁) hθ₀.le
      (show 1 - θ + θ = 1 by ring)
    have hz : downSet a b a = ∅ := by
      ext α
      simp only [downSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => h.1.not_gt h.2.1
    have hb' : downSet a b b = triangle a b := by
      ext α
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.1.trans h.2.2, h.2⟩⟩
    change (1 - θ) * (∫ α in downSet a b a, P.q α) + θ * (∫ α in downSet a b b, P.q α) ≤
      ∫ α in downSet a b x, P.q α at hcc
    rw [hz, hb', setIntegral_empty, mul_zero, zero_add, downSet_mass P ha hb hxb] at hcc
    have htri := mass_le_box P (measurableSet_triangle a x)
      (triangle_subset_plane ha (hxb.trans hb)) hax (triangle_subset_box a x)
    have hgap := (gap_le_loopWidth P ha hab hb ⟨hax, hxb⟩).trans
      (mul_le_mul_of_nonneg_right hwidth hw.le)
    have hprod : P.qMax * (x - a) ^ 2 ≤ θ * (K / 2) * (b - a) := by
      rw [hx]
      calc P.qMax * (θ * (b - a)) ^ 2 =
          (P.qMax * θ) * (b - a) * (θ * (b - a)) := by ring
        _ ≤ (K / 2) * (θ * (b - a)) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_right (mul_nonneg (qMax_pos P).le hθ₀.le) hw₁).trans hM)
            (mul_nonneg hθ₀.le hw.le)
        _ = _ := by ring
    exact le_of_mul_le_mul_left (by linarith only [hcc, htri, hgap, hprod]) hθ₀
  · have he : triangle a a = ∅ := by
      ext α
      simp only [triangle, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => (h.1.trans h.2.1).not_gt h.2.2
    simp [he]

private noncomputable def potential (x u : ℝ) : ℝ :=
  u - x - x * (Real.log u - Real.log x)

private lemma hasDerivAt_potential (x : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (potential x) ((u - x) / u) u := by
  refine (((hasDerivAt_id u).sub_const x).sub
    (((Real.hasDerivAt_log hu.ne').sub_const (Real.log x)).const_mul x)).congr_deriv ?_
  field_simp

private lemma potential_compare {x u c σ : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hc : ∀ v ∈ uIcc x u, 0 ≤ σ * (1 / v - c)) :
    0 ≤ σ * (potential x u - c * (u - x) ^ 2 / 2) := by
  let f := fun v => σ * (potential x v - c * (v - x) ^ 2 / 2)
  let f' := fun v => (σ * (1 / v - c)) * (v - x)
  have hf (v : ℝ) (hv : 0 < v) : HasDerivAt f (f' v) v := by
    refine (((hasDerivAt_potential x hv).sub
      (((((hasDerivAt_id v).sub_const x).pow 2).const_mul c).div_const 2)).const_mul
        σ).congr_deriv ?_
    simp only [f', id_eq]
    ring
  have hfx : f x = 0 := by simp [f, potential]
  have hmvt {a b : ℝ} (hab : a < b) (ha : 0 < a) :
      ∃ v ∈ Ioo a b, f' v = (f b - f a) / (b - a) :=
    exists_hasDerivAt_eq_slope f f' hab
      (fun v hv => (hf v (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => hf v (ha.trans hv.1))
  rcases lt_trichotomy x u with h | rfl | h
  · obtain ⟨v, hv, he⟩ := hmvt h hx
    have h0 := hc v (by
      rw [uIcc_of_le h.le]
      exact ⟨hv.1.le, hv.2.le⟩)
    have hh := mul_nonneg h0 (sub_nonneg.2 hv.1.le)
    change 0 ≤ f' v at hh
    rwa [he, hfx, sub_zero, le_div_iff₀ (sub_pos.2 h), zero_mul] at hh
  · simpa only [f] using hfx.ge
  · obtain ⟨v, hv, he⟩ := hmvt h hu
    have h0 := hc v (by
      rw [uIcc_comm, uIcc_of_le h.le]
      exact ⟨hv.1.le, hv.2.le⟩)
    have hh := mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 hv.2.le)
    change f' v ≤ 0 at hh
    rw [he, hfx, div_le_iff₀ (sub_pos.2 h), zero_mul] at hh
    exact sub_nonpos.1 hh

private lemma potential_lower {x u : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hx₁ : x ≤ 1) (hu₁ : u ≤ 1) : (u - x) ^ 2 / 2 ≤ potential x u := by
  have h := potential_compare (c := 1) (σ := 1) hx hu (fun v hv => by
    have hv₀ := (lt_min hx hu).trans_le hv.1
    have hv₁ := hv.2.trans (max_le hx₁ hu₁)
    rw [one_mul, sub_nonneg, le_div_iff₀ hv₀, one_mul]
    exact hv₁)
  linarith only [h]

private lemma potential_upper {x u m : ℝ} (hm : 0 < m)
    (hx : m ≤ x) (hu : m / 2 ≤ u) : potential x u ≤ (u - x) ^ 2 / m := by
  have h := potential_compare (c := 2 / m) (σ := -1) (hm.trans_le hx)
    ((half_pos hm).trans_le hu) (fun v hv => by
      have hmv : m / 2 ≤ v := (le_min (by linarith) hu).trans hv.1
      have hv₀ := (half_pos hm).trans_le hmv
      rw [neg_one_mul, neg_nonneg, sub_nonpos, div_le_div_iff₀ hv₀ hm]
      linarith)
  have he : 2 / m * (u - x) ^ 2 / 2 = (u - x) ^ 2 / m := by ring
  linarith only [h, he]

private lemma cross_le {x y r a : ℝ} (ha : 0 < a) :
    r * x * y ≤ a * x ^ 2 + (r ^ 2 / (4 * a)) * y ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * a by positivity)
  have h := sq_nonneg (2 * a * x - r * y)
  have he : 4 * a * (r ^ 2 / (4 * a)) = r ^ 2 := by field_simp
  calc (4 * a) * (r * x * y) ≤ (4 * a) * (a * x ^ 2) + r ^ 2 * y ^ 2 := by
        linarith only [show (2 * a * x - r * y) ^ 2 =
          (4 * a) * (a * x ^ 2) + r ^ 2 * y ^ 2 - (4 * a) * (r * x * y) by ring, h]
    _ = (4 * a) * (a * x ^ 2 + r ^ 2 / (4 * a) * y ^ 2) := by
      rw [mul_add, ← mul_assoc (4 * a) (r ^ 2 / (4 * a)), he, ← mul_assoc (4 * a) a]

open MathlibExt.Analysis.ODE.ComparisonBounds in
private lemma eventually_le_of_negative_drift {F F' : ℝ → ℝ} {H r T : ℝ} (hr : 0 < r)
    (hF : ∀ t ≥ T, HasDerivAt F (F' t) t)
    (h' : ∀ t ≥ T, H ≤ F t → F' t ≤ -r) :
    ∀ᶠ t in atTop, F t ≤ H := by
  have hentry : ∃ u ≥ T, F u ≤ H := by
    by_contra! hn
    let u := T + (max 0 (F T - H) + 1) / r
    have hTu : T < u := by
      dsimp only [u]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope F F' hTu
      (fun t ht => (hF t ht.1).continuousAt.continuousWithinAt) (fun t ht => hF t ht.1.le)
    have hbd := h' v hv.1.le (hn v hv.1.le).le
    rw [he, div_le_iff₀ (sub_pos.2 hTu)] at hbd
    have hu : -r * (u - T) = -(max 0 (F T - H) + 1) := by
      dsimp [u]
      rw [add_sub_cancel_left]
      field_simp
    rw [hu] at hbd
    linarith only [hbd, hn u hTu.le, le_max_right 0 (F T - H)]
  obtain ⟨u, hu, huH⟩ := hentry
  filter_upwards [eventually_ge_atTop u] with t ht
  have hh := le_of_lt_on_eq (f := fun v => F (u + v)) (f' := fun v => F' (u + v))
    (B := fun _ => H) (B' := fun _ => 0) (T := t - u)
    (fun v hv => (hF _ (by linarith [hv.1])).comp_const_add u v)
    (fun v _ => hasDerivAt_const v H) (by simpa using huH) ?_ (t - u) ⟨sub_nonneg.2 ht, le_rfl⟩
  · simpa only [add_sub_cancel] using hh
  · intro v hv he
    have h := h' (u + v) (by linarith [hv.1]) he.ge
    linarith

-- A uniform ultimate bound for a perturbed constant-vaccination system.
private lemma stable_of_small_error {β s μ B m : ℝ} (hβ : 0 < β) (hs : 0 < s)
    (hμ : 0 < μ) (hB : 0 < B) (hm : 0 < m) :
    ∃ C > 0, ∃ η₀ > 0, ∀ (I S A e : ℝ → ℝ) (x η : ℝ), m ≤ x → x ≤ 1 → 0 < η → η ≤ η₀ →
      (∀ᶠ t in atTop, 0 < I t ∧ I t ≤ 1 ∧ μ ≤ A t ∧ A t ≤ B ∧ |e t| ≤ η ∧
        HasDerivAt I (β * I t * (S t - s)) t ∧
        HasDerivAt S (-A t * (S t - s) - s * β * (I t - x) - s * e t) t) →
      ∀ᶠ t in atTop, |I t - x| ≤ C * η ∧ |S t - s| ≤ C * η := by
  let k := min (min s 1 / 2) (min (μ / (4 * β)) (μ * (s * β) / (4 * B ^ 2)))
  have hk : 0 < k :=
    lt_min (half_pos (lt_min hs zero_lt_one)) (lt_min (by positivity) (by positivity))
  have hk₀ : k ≤ min s 1 / 2 := min_le_left _ _
  have hk₁ : k * β ≤ μ / 4 := by
    have h := (min_le_right _ _ : k ≤ min (μ / (4 * β)) _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity : 0 < 4 * β)] at h
    linarith only [show k * (4 * β) = 4 * (k * β) by ring, h]
  have hk₂ : k * (B ^ 2 / (2 * (s * β))) ≤ μ / 8 := by
    have h := (min_le_right _ _ : k ≤ min (μ / (4 * β)) _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : 0 < 4 * B ^ 2)] at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (s * β))]
    linarith only [show k * (4 * B ^ 2) = 4 * (k * B ^ 2) by ring,
      show μ / 8 * (2 * (s * β)) = μ * (s * β) / 4 by ring, h]
  let l := min s 1 / 4
  let U := s / m + 1
  let c := min μ (k * (s * β)) / 4
  let F := s ^ 2 / μ + k * s / β
  let N := (F + 1) / c
  let C := U * N / l + 1
  let η₀ := min 1 (m ^ 2 / (4 * (N + 1)))
  have hl : 0 < l := div_pos (lt_min hs zero_lt_one) (by norm_num)
  have hU : 0 < U := by dsimp [U]; positivity
  have hc : 0 < c := div_pos (lt_min hμ (by positivity)) (by norm_num)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hη₀ : 0 < η₀ := lt_min zero_lt_one (by positivity)
  refine ⟨C, hC, η₀, hη₀, ?_⟩
  intro I S A e x η hx hx₁ hη hηle hODE
  let z := fun t => I t - x
  let y := fun t => S t - s
  let E := fun t => s * potential x (I t) + y t ^ 2 / 2 + k * (z t * y t)
  let D := fun t => z t ^ 2 + y t ^ 2
  let E' := fun t => -(A t) * y t ^ 2 - s * e t * y t + k * β * I t * y t ^ 2 -
    k * A t * z t * y t - k * (s * β) * z t ^ 2 - k * s * e t * z t
  have hη₁ : η ≤ 1 := hηle.trans (min_le_left _ _)
  have hsmall : N * η ^ 2 ≤ (m / 2) ^ 2 := by
    have h₁ := hηle.trans (min_le_right (1 : ℝ) (m ^ 2 / (4 * (N + 1))))
    rw [le_div_iff₀ (by positivity : 0 < 4 * (N + 1))] at h₁
    have h₂ : N * η ^ 2 ≤ N * η :=
      mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hη.le (sub_nonneg.2 hη₁)])
        hN.le
    linarith only [h₁, h₂, hη.le,
      show η * (4 * (N + 1)) = 4 * (N * η) + 4 * η by ring,
      show (m / 2) ^ 2 = m ^ 2 / 4 by ring]
  have hz_y (t : ℝ) : -(D t / 2) ≤ z t * y t ∧ z t * y t ≤ D t / 2 := by
    constructor <;> dsimp [D]
    · nlinarith only [sq_nonneg (z t + y t)]
    · nlinarith only [sq_nonneg (z t - y t)]
  obtain ⟨T, hT⟩ := eventually_atTop.1 hODE
  have hlow (t : ℝ) (ht : T ≤ t) : l * D t ≤ E t := by
    obtain ⟨hI, hI₁, -⟩ := hT t ht
    have hpot := mul_le_mul_of_nonneg_left (potential_lower (hm.trans_le hx) hI hx₁ hI₁) hs.le
    have hcross := mul_le_mul_of_nonneg_left (hz_y t).1 hk.le
    have hd : 0 ≤ D t := by dsimp [D]; positivity
    have hkD := mul_le_mul_of_nonneg_right hk₀ hd
    have hsz := mul_le_mul_of_nonneg_right (min_le_left s 1) (sq_nonneg (z t))
    have hsy := mul_le_mul_of_nonneg_right (min_le_right s 1) (sq_nonneg (y t))
    change s * ((z t) ^ 2 / 2) ≤ _ at hpot
    dsimp only [E, l]
    linarith only [hpot, hcross, hkD, hsz, hsy, show (min s 1) * D t =
      (min s 1) * z t ^ 2 + (min s 1) * y t ^ 2 by dsimp [D]; ring]
  have hupp (t : ℝ) (hh : D t ≤ N * η ^ 2) : E t ≤ U * D t := by
    have hdist : -(m / 2) ≤ z t := by
      by_contra! hn
      have hprod := mul_pos (show 0 < -(m / 2) - z t by linarith)
        (show 0 < m / 2 - z t by linarith)
      dsimp only [D] at hh
      nlinarith only [hprod, hh.trans hsmall, sq_nonneg (y t)]
    have hI : m / 2 ≤ I t := by dsimp [z] at hdist; linarith
    have hpot := mul_le_mul_of_nonneg_left (potential_upper hm hx hI) hs.le
    have hkone : k ≤ 1 := by linarith [hk₀, min_le_right s 1]
    have hcross := (mul_le_mul_of_nonneg_left (hz_y t).2 hk.le).trans
      (mul_le_of_le_one_left (show 0 ≤ D t / 2 by dsimp [D]; positivity) hkone)
    change s * potential x (I t) ≤ s * (z t ^ 2 / m) at hpot
    have hq := mul_nonneg (div_nonneg hs.le hm.le) (sq_nonneg (y t))
    dsimp only [D] at hcross
    dsimp only [E, U]
    linarith only [hpot, hcross, hq, sq_nonneg (z t), show (s / m + 1) * D t =
      s * (z t ^ 2 / m) + s / m * y t ^ 2 + z t ^ 2 + y t ^ 2 by
        dsimp [D]; ring]
  have hD (t : ℝ) (ht : T ≤ t) : HasDerivAt E (E' t) t := by
    obtain ⟨hI, _, _, _, _, hId, hSd⟩ := hT t ht
    have hyd := hSd.sub_const s
    have hzd := hId.sub_const x
    refine ((((hasDerivAt_potential x hI).comp t hId).const_mul s).add
      ((hyd.pow 2).div_const 2) |>.add ((hzd.mul hyd).const_mul k)).congr_deriv ?_
    dsimp [E', z, y]
    field_simp
    ring
  have hEst (t : ℝ) (ht : T ≤ t) : E' t ≤ -c * D t + F * η ^ 2 := by
    obtain ⟨_, hI₁, hA, hAB, he, _, _⟩ := hT t ht
    have hA₀ := hμ.le.trans hA
    have hAA : (-A t) ^ 2 ≤ B ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hAB) (add_nonneg hB.le hA₀)]
    have hyc := cross_le (r := -s) (x := y t) (y := e t) (a := μ / 4) (by positivity)
    have hzc := cross_le (r := -s) (x := z t) (y := e t) (a := s * β / 4) (by positivity)
    have hzy := cross_le (r := -A t) (x := z t) (y := y t) (a := s * β / 2) (by positivity)
    have hzy' : -A t * z t * y t ≤ (s * β / 2) * z t ^ 2 +
        (B ^ 2 / (2 * (s * β))) * y t ^ 2 := by
      refine hzy.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      rw [show 4 * (s * β / 2) = 2 * (s * β) by ring]
      exact div_le_div_of_nonneg_right hAA (by positivity)
    have hzy'' := mul_le_mul_of_nonneg_left hzy' hk.le
    have hzc' := mul_le_mul_of_nonneg_left hzc hk.le
    have hAe := mul_le_mul_of_nonneg_right hA (sq_nonneg (y t))
    have hI' := (mul_le_of_le_one_right (mul_nonneg hk.le hβ.le) hI₁).trans hk₁
    have hIy := mul_le_mul_of_nonneg_right hI' (sq_nonneg (y t))
    have hky := mul_le_mul_of_nonneg_right hk₂ (sq_nonneg (y t))
    have he₂ : e t ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (e t)]
      exact pow_le_pow_left₀ (abs_nonneg _) he 2
    have hFe := mul_le_mul_of_nonneg_left he₂ hF
    have hcy := mul_le_mul_of_nonneg_right
      (show c ≤ μ / 4 from div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      (sq_nonneg (y t))
    have hcz := mul_le_mul_of_nonneg_right
      (show c ≤ k * (s * β) / 4 from div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      (sq_nonneg (z t))
    have hsy : (-s) ^ 2 / (4 * (μ / 4)) = s ^ 2 / μ := by ring
    have hsz : (-s) ^ 2 / (4 * (s * β / 4)) = s / β := by field_simp
    rw [hsy] at hyc
    rw [hsz] at hzc'
    dsimp only [E', D]
    dsimp only [F] at hFe ⊢
    have hyce : -s * e t * y t ≤ μ / 4 * y t ^ 2 + s ^ 2 / μ * e t ^ 2 := by
      nlinarith only [hyc]
    have hzce : -k * s * e t * z t ≤ k * (s * β) / 4 * z t ^ 2 + k * s / β * e t ^ 2 := by
      calc -k * s * e t * z t = k * (-s * z t * e t) := by ring
        _ ≤ k * (s * β / 4 * z t ^ 2 + s / β * e t ^ 2) := hzc'
        _ = _ := by ring
    have hzyc : -k * A t * z t * y t ≤ k * (s * β) / 2 * z t ^ 2 + μ / 8 * y t ^ 2 := by
      calc -k * A t * z t * y t = k * (-A t * z t * y t) := by ring
        _ ≤ k * (s * β / 2 * z t ^ 2 + B ^ 2 / (2 * (s * β)) * y t ^ 2) := hzy''
        _ = k * (s * β) / 2 * z t ^ 2 + k * (B ^ 2 / (2 * (s * β))) * y t ^ 2 := by ring
        _ ≤ _ := add_le_add (le_refl _) hky
    nlinarith only [hyce, hzce, hzyc, hAe, hIy, hFe, hcy, hcz,
      mul_nonneg hμ.le (sq_nonneg (y t))]
  have hneg (t : ℝ) (ht : T ≤ t) (hEt : U * N * η ^ 2 ≤ E t) : E' t ≤ -η ^ 2 := by
    have hDt : N * η ^ 2 ≤ D t := by
      by_contra! hn
      have hh := mul_lt_mul_of_pos_left hn hU
      linarith only [hh, hupp t hn.le, hEt, show U * (N * η ^ 2) = U * N * η ^ 2 by ring]
    have hN' : c * N = F + 1 := by dsimp [N]; field_simp
    nlinarith only [hEst t ht, mul_le_mul_of_nonneg_left hDt hc.le,
      congrArg (fun r : ℝ => r * η ^ 2) hN']
  have hev := eventually_le_of_negative_drift (by positivity : 0 < η ^ 2) hD hneg
  filter_upwards [hev, eventually_ge_atTop T] with t ht htT
  have hDt : D t ≤ (U * N / l) * η ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith only [hlow t htT, ht]
  have hC₂ : U * N / l ≤ C ^ 2 := by
    dsimp [C]
    nlinarith only [show 0 ≤ U * N / l by positivity, sq_nonneg (U * N / l)]
  have hDt' := hDt.trans (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg η))
  have hηC : 0 ≤ C * η := mul_nonneg hC.le hη.le
  have hcomponent (w : ℝ) (hw : w ^ 2 ≤ D t) : |w| ≤ C * η := by
    have hsq : w ^ 2 ≤ (C * η) ^ 2 := by simpa only [mul_pow] using hw.trans hDt'
    exact (sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hηC)
  exact ⟨hcomponent _ (le_add_of_nonneg_right (sq_nonneg _)),
    hcomponent _ (le_add_of_nonneg_left (sq_nonneg _))⟩

private lemma mass_plane_eq (P : Params) :
    ∫ α in plane, P.q α = ∫ α in triangle 0 1, P.q α := by
  apply setIntegral_congr_set
  filter_upwards [ae_fst_ne 0, ae_snd_ne 1] with α ha hb
  change (0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1) ↔ (0 < α.1 ∧ α.1 < α.2 ∧ α.2 < 1)
  exact ⟨fun h => ⟨h.1.lt_of_ne ha.symm, h.2.1, h.2.2.lt_of_ne hb⟩,
    fun h => ⟨h.1.le, h.2.1, h.2.2.le⟩⟩

open MathlibExt.Analysis.Control.NonIdealRelay in
private lemma relay_eventually_constant {I : ℝ → ℝ} {α : ℝ × ℝ} {n : ℝ}
    (hα : α.1 < α.2) (hn : n = 0 ∨ n = 1) (hI : ContinuousOn I (Ici 0))
    (havoid : (∀ᶠ t in atTop, α.1 < I t) ∨ (∀ᶠ t in atTop, I t < α.2)) :
    (∀ᶠ t in atTop, relay I α n t = 0) ∨ (∀ᶠ t in atTop, relay I α n t = 1) := by
  classical
  let on := IsOn α.1 α.2 (decide (n = 1)) I
  have hr (t : ℝ) : relay I α n t = if on t then 1 else 0 :=
    relay_eq_ite_isOn hα hn (hI.mono fun _ h => h.1)
  rcases havoid with hl | hu
  · obtain ⟨T, hT⟩ := eventually_atTop.1 hl
    by_cases h : ∃ t ≥ T, on t
    · obtain ⟨u, hu, hon⟩ := h
      right
      filter_upwards [eventually_ge_atTop u] with t ht
      have hot := IsOn.of_forall_lt hon ht (fun v hv => hT v (hu.trans hv.1.le))
      simp only [hr, show on t from hot, ite_true]
    · left
      filter_upwards [eventually_ge_atTop T] with t ht
      simp only [hr, show ¬ on t from fun hh => h ⟨t, ht, hh⟩, ite_false]
  · obtain ⟨T, hT⟩ := eventually_atTop.1 hu
    by_cases h : ∃ t ≥ T, ¬ on t
    · obtain ⟨u, hu, hoff⟩ := h
      left
      filter_upwards [eventually_ge_atTop u] with t ht
      have hot := not_isOn_of_forall_lt hoff ht (fun v hv => hT v (hu.trans hv.1.le))
      simp only [hr, show ¬ on t from hot, ite_false]
    · right
      filter_upwards [eventually_ge_atTop T] with t ht
      have hon : on t := by by_contra hh; exact h ⟨t, ht, hh⟩
      simp only [hr, hon, ite_true]

-- Relays outside the triangle of limiting excursions have an eventual state almost everywhere.
private lemma exists_asymptotic_rate {P : Params} {ν : ℝ × ℝ → ℝ} {I S : ℝ → ℝ}
    (h : IsSolution P ν I S) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hl : ∀ x < a, ∀ᶠ t in atTop, x < I t) (hu : ∀ x > b, ∀ᶠ t in atTop, I t < x) :
    ∃ r : ℝ × ℝ → ℝ, ∃ v : ℝ,
      P.vNat ≤ v ∧ v ≤ P.vNat + (∫ α in plane, P.q α) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
        |preisach P.q P.vNat ν I t - v| ≤ (∫ α in triangle a b, P.q α) + ε) ∧
      (a = b → IsInitialState r a ∧ v = stateRate P r) := by
  classical
  let R := fun t α => relay I α (ν α) t
  let r (α : ℝ × ℝ) : ℝ := if α.2 ≤ a then 1 else if b ≤ α.1 then 0 else
    if ∀ᶠ t in atTop, R t α = 1 then 1 else 0
  let U := plane \ triangle a b
  have hU : MeasurableSet U := measurableSet_plane.diff (measurableSet_triangle a b)
  have hUs : U ⊆ plane := sdiff_subset
  have hr01 (α : ℝ × ℝ) : r α = 0 ∨ r α = 1 := by unfold r; split_ifs <;> simp
  have hR01 (t : ℝ) (α : ℝ × ℝ) (hα : α ∈ plane) : R t α = 0 ∨ R t α = 1 :=
    relay_eq_zero_or_eq_one (h.initialState.2 α hα).1
  have hRm (t : ℝ) : AEMeasurable (R t) (volume.restrict plane) :=
    aemeasurable_relay h.initialState.1 t
  have hRa : ∀ᵐ α ∂(volume.restrict U), ∀ᶠ t in atTop, R t α = r α := by
    filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae (ae_fst_ne a),
      ae_restrict_of_ae (ae_fst_ne b), ae_restrict_of_ae (ae_snd_ne a),
      ae_restrict_of_ae (ae_snd_ne b)] with α hα h₁a h₁b h₂a h₂b
    have hp : α ∈ plane := hUs hα
    by_cases h₂ : α.2 ≤ a
    · filter_upwards [hl _ (h₂.lt_of_ne h₂a), eventually_ge_atTop 0] with t ht ht₀
      simpa only [r, ite_eq_left h₂] using
        (relay_eq_one_of_le (ν₀ := ν α) hp.2.1 ht₀ ht.le)
    by_cases h₁ : b ≤ α.1
    · filter_upwards [hu _ (h₁.lt_of_ne h₁b.symm), eventually_ge_atTop 0] with t ht ht₀
      simpa only [r, ite_eq_right h₂, ite_eq_left h₁] using
        (relay_eq_zero_of_le (ν₀ := ν α) ht₀ ht.le)
    have hn : α.1 < a ∨ b < α.2 := by
      by_contra! hn
      exact hα.2 ⟨hn.1.lt_of_ne h₁a.symm, hp.2.1, hn.2.lt_of_ne h₂b⟩
    have hc : ContinuousOn I (Ici 0) :=
      fun t ht => (h.hasDerivWithinAt_I t ht).continuousWithinAt
    obtain hh | hh := relay_eventually_constant hp.2.1 (h.initialState.2 α hp).1 hc
      (hn.imp (fun hlt => hl _ hlt) (fun hlt => hu _ hlt))
    · have hnot : ¬ ∀ᶠ t in atTop, R t α = 1 := by
        intro hyes
        obtain ⟨t, ht0, ht1⟩ := (hh.and hyes).exists
        change R t α = 0 at ht0
        norm_num [ht0] at ht1
      simpa only [r, ite_eq_right h₂, ite_eq_right h₁, ite_eq_right hnot] using hh
    · have hyes : ∀ᶠ t in atTop, R t α = 1 := hh
      simpa only [r, ite_eq_right h₂, ite_eq_right h₁, ite_eq_left hyes] using hyes
  have hRlim : ∀ᵐ α ∂(volume.restrict U), Tendsto (fun t => R t α) atTop (𝓝 (r α)) :=
    hRa.mono fun α hα => tendsto_const_nhds.congr' (hα.mono fun _ he => he.symm)
  have hrm := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun t => (hRm t).mono_measure (Measure.restrict_mono hUs le_rfl)) hRlim
  have hfi (t : ℝ) : IntegrableOn (fun α => P.q α * R t α) plane :=
    integrableOn_of_bounded P (P.measurable_q.aemeasurable.mul (hRm t)) fun α hα => by
      rcases hR01 t α hα with hr | hr <;> simp [hr, (qMax_pos P).le,
        abs_of_pos (P.q_pos α hα), P.q_le α hα]
  have hq_mono (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (hsp : s ⊆ plane)
      (f : ℝ × ℝ → ℝ) (hf : ∀ α ∈ s, f α = 0 ∨ f α = 1)
      (hfi : IntegrableOn (fun α => P.q α * f α) s) :
      0 ≤ (∫ α in s, P.q α * f α) ∧ (∫ α in s, P.q α * f α) ≤ ∫ α in s, P.q α := by
    constructor
    · refine setIntegral_nonneg hs fun α hα => ?_
      rcases hf α hα with hr | hr <;> simp [hr, (P.q_pos α (hsp hα)).le]
    · refine integral_mono_ae hfi ((integrableOn_q P).mono_set hsp) ?_
      filter_upwards [ae_restrict_mem hs] with α hα
      rcases hf α hα with hr | hr <;> simp [hr, (P.q_pos α (hsp hα)).le]
  have hUf : volume U ≠ ⊤ := ne_top_of_le_ne_top volume_plane_finite (measure_mono hUs)
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf
  have hrf : IntegrableOn (fun α => P.q α * r α) U := by
    refine (integrable_const P.qMax).mono'
      (P.measurable_q.aemeasurable.mul hrm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with α hα
    rcases hr01 α with hr | hr <;> simp [hr, Real.norm_eq_abs, (qMax_pos P).le,
      abs_of_pos (P.q_pos α (hUs hα)), P.q_le α (hUs hα)]
  let v := P.vNat + ∫ α in U, P.q α * r α
  refine ⟨r, v, ?_, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (hq_mono U hU hUs r (fun α _ => hr01 α) hrf).1
  · exact add_le_add (le_refl _) ((hq_mono U hU hUs r (fun α _ => hr01 α) hrf).2.trans
      (mass_mono P measurableSet_plane Subset.rfl hUs))
  · intro ε hε
    have hlim : Tendsto (fun t => ∫ α in U, P.q α * R t α) atTop
        (𝓝 (∫ α in U, P.q α * r α)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => P.qMax)
        (Eventually.of_forall fun t => (hfi t |>.mono_set hUs).1)
        (Eventually.of_forall fun t => ?_) (integrable_const _) ?_
      · filter_upwards [ae_restrict_mem hU] with α hα
        rcases hR01 t α (hUs hα) with hr | hr <;> simp [hr, Real.norm_eq_abs, (qMax_pos P).le,
          abs_of_pos (P.q_pos α (hUs hα)), P.q_le α (hUs hα)]
      · exact hRlim.mono fun α hα => hα.const_mul (P.q α)
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with t ht
    rw [Real.dist_eq] at ht
    have hTp := triangle_subset_plane ha hb
    have heq := setIntegral_sdiff (measurableSet_triangle a b) (hfi t) hTp
    have hbound := hq_mono (triangle a b) (measurableSet_triangle a b) hTp (R t)
      (fun α hα => hR01 t α (hTp hα)) ((hfi t).mono_set hTp)
    have hv : preisach P.q P.vNat ν I t - v =
        ((∫ α in U, P.q α * R t α) - ∫ α in U, P.q α * r α) +
          ∫ α in triangle a b, P.q α * R t α := by
      change (∫ α in U, P.q α * R t α) = _ at heq
      unfold preisach
      dsimp only [v, R] at *
      linarith only [heq]
    rw [hv]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hbound.1]; linarith only [ht, hbound.2])
  · intro hab
    have he : U = plane := by
      have hsub : triangle a b = ∅ := by
        subst b
        ext α
        exact ⟨fun ha => (ha.1.trans ha.2.1).not_gt ha.2.2 |>.elim, fun h => h.elim⟩
      simp [U, hsub]
    refine ⟨⟨he ▸ hrm, fun α hα => ⟨hr01 α, ?_, ?_⟩⟩, ?_⟩
    · intro ha₁
      have h₂ : ¬ α.2 ≤ a := not_le.2 (ha₁.trans_lt hα.2.1)
      simp only [r, ite_eq_right h₂, ite_eq_left (hab ▸ ha₁)]
    · intro ha₂
      simp only [r, ite_eq_left ha₂]
    · simp only [v, he, stateRate]

private def EndemicConvergence (P : Params) : Prop :=
  ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
    ∃ x r, IsEndemicEquilibrium P x r ∧ Tendsto I atTop (𝓝 x) ∧
      Tendsto S atTop (𝓝 (P.δ / P.β))

private lemma exists_width_threshold {β γ μ vNat M : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hvNat : 0 ≤ vNat) (hM : 0 < M) :
    ∃ L > 0, ∀ P : Params, P.β = β → P.γ = γ → P.μ = μ → P.vNat = vNat → P.qMax = M →
      1 < P.R0 → HasConvexLoops P.q → loopWidth P.q < L → EndemicConvergence P := by
  let s := (γ + μ) / β
  have hs : 0 < s := div_pos (add_pos hγ hμ) hβ
  have hsβ : s * β = γ + μ := div_mul_cancel₀ _ hβ.ne'
  let d := μ / s - μ - vNat
  have hd_of_R {P : Params} (hβP : P.β = β) (hγP : P.γ = γ) (hμP : P.μ = μ)
      (hvP : P.vNat = vNat) (hR : 1 < P.R0) : 0 < d := by
    rw [Params.R0, Params.δ, hβP, hγP, hμP, hvP, one_lt_div (by positivity)] at hR
    dsimp only [d]
    rw [sub_pos, lt_sub_iff_add_lt, lt_div_iff₀ hs]
    apply lt_of_mul_lt_mul_right _ hβ.le
    calc (vNat + μ) * s * β = (γ + μ) * (μ + vNat) := by rw [mul_assoc, hsβ]; ring
      _ < μ * β := by simpa only [mul_comm β μ] using hR
  by_cases hd : 0 < d
  · let m := d / (2 * β)
    let B := β + vNat + M + μ
    have hm : 0 < m := by dsimp [m]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    obtain ⟨C, hC, η₀, hη₀, hstable⟩ := stable_of_small_error hβ hs hμ hB hm
    let K := min (d / 2) (min (η₀ / 2) (1 / (8 * C)))
    have hK : 0 < K := lt_min (half_pos hd) (lt_min (half_pos hη₀) (by positivity))
    have hKd : K ≤ d / 2 := min_le_left _ _
    have hKη : K ≤ η₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hKC : K ≤ 1 / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
    let θ := min (1 / 2) (K / (2 * M))
    have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hθK : M * θ ≤ K / 2 := by
      have ht : θ ≤ K / (2 * M) := min_le_right _ _
      rw [le_div_iff₀ (by positivity : 0 < 2 * M)] at ht
      nlinarith only [ht]
    refine ⟨θ * (K / 2), by positivity, ?_⟩
    intro P hβP hγP hμP hvP hMP _ hconv hwidth ν I S hsol
    have hδP : P.δ = γ + μ := by simp only [Params.δ, hγP, hμP]
    have hmass (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
        ∫ α in triangle a b, P.q α ≤ K * (b - a) :=
      mass_le_of_narrow P hconv hθ hθ₁ (by simpa only [hMP] using hθK) hwidth.le ha hab hb
    have hmass₁ : ∫ α in plane, P.q α ≤ K := by
      rw [mass_plane_eq]
      simpa using hmass 0 1 le_rfl zero_le_one le_rfl
    let a := liminf I atTop
    let b := limsup I atTop
    have hdomain (t : ℝ) (ht : 0 ≤ t) : (I t, S t) ∈ domain :=
      hsol.mem_domain_of_nonneg ht
    have hi (t : ℝ) (ht : 0 ≤ t) : 0 < I t ∧ I t ≤ 1 :=
      ⟨(hdomain t ht).1, (le_add_of_nonneg_right (hdomain t ht).2.1.le).trans (hdomain t ht).2.2⟩
    have hI₀ : ∀ᶠ t in atTop, 0 ≤ I t := (eventually_ge_atTop 0).mono fun t ht => (hi t ht).1.le
    have hI₁ : ∀ᶠ t in atTop, I t ≤ 1 := (eventually_ge_atTop 0).mono fun t ht => (hi t ht).2
    have hbd₀ : atTop.IsBoundedUnder (· ≥ ·) I := ⟨0, hI₀⟩
    have hbd₁ : atTop.IsBoundedUnder (· ≤ ·) I := ⟨1, hI₁⟩
    have ha : 0 ≤ a := le_liminf_of_le hbd₁.isCoboundedUnder_ge hI₀
    have hb : b ≤ 1 := limsup_le_of_le hbd₀.isCoboundedUnder_le hI₁
    have hab : a ≤ b := liminf_le_limsup hbd₁ hbd₀
    obtain ⟨r, v, hv₀, hv₁, herror, hr⟩ := exists_asymptotic_rate hsol ha hb
      (fun _ hx => eventually_lt_of_lt_liminf hx hbd₀)
      (fun _ hx => eventually_lt_of_limsup_lt hx hbd₁)
    let x := (μ / s - μ - v) / β
    have hmx : m ≤ x := by
      have hv : v ≤ vNat + d / 2 :=
        hv₁.trans (add_le_add (le_refl _) (hmass₁.trans hKd)) |>.trans_eq (by rw [hvP])
      change d / (2 * β) ≤ (μ / s - μ - v) / β
      rw [show d / (2 * β) = (d / 2) / β by ring]
      exact div_le_div_of_nonneg_right (by dsimp [d] at *; linarith only [hv]) hβ.le
    have hx₁ : x ≤ 1 := by
      have hv : 0 ≤ v := hvNat.trans (hvP ▸ hv₀)
      dsimp only [x]
      rw [div_le_iff₀ hβ, one_mul]
      have hμs : μ / s ≤ β := by
        rw [div_le_iff₀ hs, mul_comm β s, hsβ]
        linarith only [hγ]
      linarith only [hv, hμs, hμ]
    let V := preisach P.q P.vNat ν I
    let A := fun t => β * I t + V t + μ
    let e := fun t => V t - v
    have hν (α : ℝ × ℝ) (hα : α ∈ plane) : ν α = 0 ∨ ν α = 1 :=
      (hsol.initialState.2 α hα).1
    have hbound (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ η₀)
        (herr : ∀ᶠ t in atTop, |e t| ≤ η) :
        ∀ᶠ t in atTop, |I t - x| ≤ C * η ∧ |S t - s| ≤ C * η := by
      apply hstable I S A e x η hmx hx₁ hη hη₁
      filter_upwards [eventually_gt_atTop (0 : ℝ), herr] with t ht hert
      have hV₀ : vNat ≤ V t := by
        simpa only [V, hvP] using (le_preisach (I := I) (t := t) (vNat := P.vNat)
          (fun α hα => (P.q_pos α hα).le) hν)
      have hV₁ : V t ≤ vNat + M * I t := by
        simpa only [V, hvP, hMP] using preisach_le (vNat := P.vNat)
          (fun α hα => ⟨(P.q_pos α hα).le, P.q_le α hα⟩) hν ht.le (hi t ht.le).1.le
      have hI := (hsol.hasDerivWithinAt_I t ht.le).hasDerivAt (Ici_mem_nhds ht)
      have hS := (hsol.hasDerivWithinAt_S t ht.le).hasDerivAt (Ici_mem_nhds ht)
      refine ⟨(hi t ht.le).1, (hi t ht.le).2, ?_, ?_, hert, hI.congr_deriv ?_, hS.congr_deriv ?_⟩
      · dsimp [A]
        linarith only [hV₀, hvNat, mul_nonneg hβ.le (hi t ht.le).1.le]
      · dsimp [A, B]
        linarith only [hV₁, mul_le_of_le_one_right hβ.le (hi t ht.le).2,
          mul_le_of_le_one_right hM.le (hi t ht.le).2]
      · rw [hβP, hδP, ← hsβ]
        ring
      · rw [hβP, hμP]
        change -(β * I t * S t) - V t * S t - μ * S t + μ =
          -(β * I t + V t + μ) * (S t - s) - s * β * (I t - x) - s * (V t - v)
        have hx : s * β * x = μ - s * μ - s * v := by
          dsimp only [x]
          field_simp
        linarith only [hx]
    -- The ultimate bound gives a strict contraction of any positive limiting excursion.
    have heq : a = b := by
      by_contra! hne
      have hw : 0 < b - a := sub_pos.2 (hab.lt_of_ne hne)
      have hw₁ : b - a ≤ 1 := (sub_le_self _ ha).trans hb
      let η := 2 * K * (b - a)
      have hη : 0 < η := by positivity
      have hη₁ : η ≤ η₀ := by
        have hK' := mul_le_of_le_one_right hK.le hw₁
        dsimp [η]
        linarith only [hK', hKη, show 2 * K * (b - a) = 2 * (K * (b - a)) by ring]
      have herr : ∀ᶠ t in atTop, |e t| ≤ η := by
        filter_upwards [herror (K * (b - a)) (mul_pos hK hw)] with t ht
        have hh := hmass a b ha hab hb
        change |e t| ≤ _ at ht
        dsimp [η]
        linarith only [ht, hh]
      have hbounded := hbound η hη hη₁ herr
      have hl : x - C * η ≤ a := le_liminf_of_le hbd₁.isCoboundedUnder_ge <|
        hbounded.mono fun t ht => by
          have hl := (abs_le.1 ht.1).1
          linarith only [hl]
      have hu : b ≤ x + C * η := limsup_le_of_le hbd₀.isCoboundedUnder_le <|
        hbounded.mono fun t ht => by
          have hu := (abs_le.1 ht.1).2
          linarith only [hu]
      have hh : 2 * (C * η) ≤ (b - a) / 2 := by
        have hK' := hKC
        rw [le_div_iff₀ (by positivity : 0 < 8 * C)] at hK'
        have hk := mul_le_mul_of_nonneg_right hK' hw.le
        dsimp [η]
        nlinarith only [hk]
      linarith only [hl, hu, hh, hw]
    have htiny (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ t in atTop, |I t - x| < ε ∧ |S t - s| < ε := by
      let η := min η₀ (ε / (2 * C))
      have hη : 0 < η := lt_min hη₀ (by positivity)
      have herr : ∀ᶠ t in atTop, |e t| ≤ η := by
        filter_upwards [herror η hη] with t ht
        have hh : ∫ α in triangle a b, P.q α ≤ 0 := by
          simpa only [heq, sub_self, mul_zero] using hmass a b ha hab hb
        change |e t| ≤ _ at ht
        linarith only [ht, hh]
      have hηε : C * η < ε := by
        have hh : η ≤ ε / (2 * C) := min_le_right _ _
        rw [le_div_iff₀ (by positivity : 0 < 2 * C)] at hh
        nlinarith only [hε, hh]
      exact (hbound η hη (min_le_left _ _) herr).mono fun _ ht =>
        ⟨ht.1.trans_lt hηε, ht.2.trans_lt hηε⟩
    have hIlim : Tendsto I atTop (𝓝 x) := Metric.tendsto_nhds.2 fun ε hε =>
      (htiny ε hε).mono fun _ ht => Real.dist_eq _ _ ▸ ht.1
    have hSlim : Tendsto S atTop (𝓝 s) := Metric.tendsto_nhds.2 fun ε hε =>
      (htiny ε hε).mono fun _ ht => Real.dist_eq _ _ ▸ ht.2
    have haLim : Tendsto I atTop (𝓝 a) :=
      tendsto_of_le_liminf_of_limsup_le le_rfl heq.ge hbd₁ hbd₀
    have hxa : x = a := tendsto_nhds_unique hIlim haLim
    obtain ⟨hrinit, hrv⟩ := hr heq
    have hxEq : x = P.μ / P.δ - (P.μ + stateRate P r) / P.β := by
      rw [hμP, hδP, hβP, ← hrv, ← hsβ]
      dsimp only [x]
      field_simp
      ring
    refine ⟨x, r, ⟨hxa ▸ hrinit, hm.trans_le hmx, hxEq⟩, hIlim, ?_⟩
    simpa only [hδP, hβP] using hSlim
  · refine ⟨1, zero_lt_one, ?_⟩
    intro P hβP hγP hμP hvP _ hR _ _
    exact (hd (hd_of_R hβP hγP hμP hvP hR)).elim

private lemma value_eq_of_periodic_tendsto {f : ℝ → ℝ} {x p : ℝ} (hp : 0 < p)
    (hper : ∀ t, 0 ≤ t → f (t + p) = f t) (hx : Tendsto f atTop (𝓝 x))
    {t : ℝ} (ht : 0 ≤ t) : f t = x := by
  have hvals (n : ℕ) : f (t + p * n) = f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hper _ (by positivity), ih]
  have hseq : Tendsto (fun n : ℕ => t + p * n) atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.const_mul_atTop hp)
  exact tendsto_nhds_unique tendsto_const_nhds ((hx.comp hseq).congr hvals)

end Helpers

/-- **Global convergence for convex, narrow hysteresis loops.** There is a function `L₀` of
`(β, γ, μ, vNat, M)`, positive whenever `β, γ, μ, M > 0` and `vNat ≥ 0`, with the following
property. If `R₀ > 1`, the hysteresis loops are convex (`HasConvexLoops`) and
`loopWidth q < L₀ β γ μ vNat qMax`, then every solution whose densities `I` and `S` are periodic on
`[0, ∞)` with some period `p > 0` is constant on `[0, ∞)`, and every solution converges to an
endemic equilibrium (`I → x` and `S → δ / β` for an endemic equilibrium `(x, νₑ)`).

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, Theorem 2 and its proof, eqs. (65), (70) and (71). -/
public theorem tendsto_endemic_of_hasConvexLoops :
    ∃ L₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ β γ μ vNat M : ℝ, 0 < β → 0 < γ → 0 < μ → 0 ≤ vNat → 0 < M →
        0 < L₀ β γ μ vNat M) ∧
      ∀ P : Params, 1 < P.R0 → HasConvexLoops P.q →
        loopWidth P.q < L₀ P.β P.γ P.μ P.vNat P.qMax →
        (∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S → ∀ p > 0,
          (∀ t, 0 ≤ t → I (t + p) = I t ∧ S (t + p) = S t) →
          ∀ t, 0 ≤ t → I t = I 0 ∧ S t = S 0) ∧
        ∀ (ν : ℝ × ℝ → ℝ) (I S : ℝ → ℝ), IsSolution P ν I S →
          ∃ x νe, IsEndemicEquilibrium P x νe ∧ Tendsto I atTop (𝓝 x) ∧
            Tendsto S atTop (𝓝 (P.δ / P.β))
    := by
  classical
  let L₀ (β γ μ vNat M : ℝ) : ℝ :=
    if h : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ vNat ∧ 0 < M then
      (exists_width_threshold h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
    else 1
  refine ⟨L₀, ?_, ?_⟩
  · intro β γ μ vNat M hβ hγ hμ hvNat hM
    have h := (exists_width_threshold hβ hγ hμ hvNat hM).choose_spec.1
    have hgood : 0 < β ∧ 0 < γ ∧ 0 < μ ∧ 0 ≤ vNat ∧ 0 < M := ⟨hβ, hγ, hμ, hvNat, hM⟩
    simpa only [L₀, dite_eq_left hgood] using h
  · intro P hR hconv hwidth
    have hM := qMax_pos P
    have hpar := (exists_width_threshold P.β_pos P.γ_pos P.μ_pos P.vNat_nonneg hM).choose_spec
    have hgood : 0 < P.β ∧ 0 < P.γ ∧ 0 < P.μ ∧ 0 ≤ P.vNat ∧ 0 < P.qMax :=
      ⟨P.β_pos, P.γ_pos, P.μ_pos, P.vNat_nonneg, hM⟩
    simp only [L₀, dite_eq_left hgood] at hwidth
    have hc := hpar.2 P rfl rfl rfl rfl rfl hR hconv hwidth
    refine ⟨?_, hc⟩
    intro ν I S hsol p hp hper t ht
    obtain ⟨x, r, _, hi, hs⟩ := hc ν I S hsol
    have hI u hu := value_eq_of_periodic_tendsto hp (fun w hw => (hper w hw).1) hi
      (t := u) hu
    have hS u hu := value_eq_of_periodic_tendsto hp (fun w hw => (hper w hw).2) hs
      (t := u) hu
    exact ⟨(hI t ht).trans (hI 0 le_rfl).symm, (hS t ht).trans (hS 0 le_rfl).symm⟩

end WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted
