/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.MeasureTheory.Geometry.BrunnMinkowski
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected cuts in the Brunn–Minkowski inequality

Compare a compact set with a ball by splitting both sets perpendicular to a given
unit vector. The two sums can be separated even when the caps of the ball overlap,
provided the two pieces of the compact set leave a thin slab between them.
-/

open MeasureTheory Set Metric Filter
open scoped Pointwise ENNReal Topology RealInnerProductSpace

noncomputable section

namespace MathlibExt.Analysis.AsymmetricCapacity

variable {n : ℕ}

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Bernoulli's inequality applied to the reciprocal root controls the gain from
using a larger cap. -/
private lemma root_gain {a b z e : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ (1 + e) * a) (hz : 1 ≤ z) (hpow : a * z ^ n = b) :
    n * a + (1 - e) * (b - a) ≤ n * a * z := by
  have hb := ha.trans_le hab
  have hz' : 0 < z := by linarith
  have he : 0 ≤ e := by nlinarith
  have h₁ : 1 + (n : ℝ) * (z⁻¹ - 1) ≤ a / b := by
    have h := one_add_mul_le_pow (show -2 ≤ z⁻¹ - 1 by
      linarith [inv_pos.mpr hz']) n
    rw [show 1 + (z⁻¹ - 1) = z⁻¹ by ring, inv_pow] at h
    rwa [← hpow, div_mul_eq_div_div, div_self ha.ne', one_div]
  have h₂ : 2 ≤ z + z⁻¹ := by
    field_simp
    nlinarith [sq_nonneg (z - 1)]
  have h₃ : 1 - a / b ≤ (n : ℝ) * (z - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]
  have h₄ : 1 - e ≤ a / b := by
    rw [le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left hab he]
  calc
    _ ≤ n * a + a / b * (b - a) := by gcongr
    _ = n * a + a * (1 - a / b) := by field_simp
    _ ≤ n * a + a * (n * (z - 1)) := by gcongr
    _ = _ := by ring

/-- For positive-volume compact sets `A, B` in real dimension `n > 0` and `t ≥ 0`,
Brunn–Minkowski gives the finite-increment estimate
`|A + t B| ≥ |A| + t n |A| (|B|/|A|)^(1/n)`, where `|·|` denotes volume. -/
public lemma expansion (hn : 0 < n) {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A)
    (hB : IsCompact B) (ha : 0 < volume.real A) (hb : 0 < volume.real B)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real A + t * (n * volume.real A * (volume.real B / volume.real A) ^ (n : ℝ)⁻¹) ≤
      volume.real (A + t • B) := by
  have hA' := nonempty_of_measure_ne_zero (μ := volume) (s := A) (by
    intro h; simp [measureReal_def, h] at ha)
  have hB' := nonempty_of_measure_ne_zero (μ := volume) (s := B) (by
    intro h; simp [measureReal_def, h] at hb)
  have hC := hA.add (hB.smul t)
  have h := MathlibExt.MeasureTheory.Geometry.BrunnMinkowskiWanted.brunn_minkowski
    hn hA hA' (hB.smul t) (hB'.image _)
  rw [one_div] at h
  have hr : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h' := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hr hC.measure_lt_top.ne) h
  change ((volume A) ^ (n : ℝ)⁻¹ + (volume (t • B)) ^ (n : ℝ)⁻¹).toReal ≤ _ at h'
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hr hA.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg hr (hB.smul t).measure_lt_top.ne),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    Measure.addHaar_smul_of_nonneg _ ht, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht n), Real.mul_rpow (pow_nonneg ht n) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast ht hn.ne'] at h'
  let z := (volume.real B / volume.real A) ^ (n : ℝ)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos (by positivity) _
  have hp : volume.real A ^ (n : ℝ)⁻¹ * z = volume.real B ^ (n : ℝ)⁻¹ := by
    dsimp [z]
    rw [Real.div_rpow hb.le ha.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']
  calc
    _ = volume.real A * (1 + n * (t * z)) := by dsimp [z]; ring
    _ ≤ volume.real A * (1 + t * z) ^ n := by
      exact mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by
        linarith [mul_nonneg ht hz.le]) n) ha.le
    _ = (volume.real A ^ (n : ℝ)⁻¹ * (1 + t * z)) ^ n := by
      rw [mul_pow, Real.rpow_inv_natCast_pow ha.le hn.ne']
    _ ≤ (volume.real (A + t • B) ^ (n : ℝ)⁻¹) ^ n := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_add, mul_one, mul_left_comm _ t, hp]
      exact h'
    _ = _ := Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

private def lower (F : Set (Space n)) (u : Space n) (s : ℝ) := F ∩ {x | ⟪u, x⟫ ≤ s}

private def upper (F : Set (Space n)) (u : Space n) (s : ℝ) := F ∩ {x | s ≤ ⟪u, x⟫}

private lemma compact_lower {F : Set (Space n)} (hF : IsCompact F) (u : Space n) (s : ℝ) :
    IsCompact (lower F u s) :=
  hF.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)

private lemma compact_upper {F : Set (Space n)} (hF : IsCompact F) (u : Space n) (s : ℝ) :
    IsCompact (upper F u s) :=
  hF.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))

private lemma null_cut {u : Space n} (hu : ‖u‖ = 1) (s : ℝ) :
    volume {x | ⟪u, x⟫ = s} = 0 := by
  let L := innerSL ℝ u
  have hL : Function.Surjective L := by
    intro t
    exact ⟨t • u, by simp [L, hu]⟩
  have h : Convex ℝ (L ⁻¹' Iic s) := (convex_Iic s).linear_preimage L.toLinearMap
  have e := h.addHaar_frontier volume
  rw [L.frontier_preimage hL, frontier_Iic] at e
  exact e

private lemma split_volume {F : Set (Space n)} (hF : IsCompact F) {u : Space n}
    (hu : ‖u‖ = 1) (s : ℝ) :
    volume.real (lower F u s) + volume.real (upper F u s) = volume.real F := by
  have hd : AEDisjoint volume (lower F u s) (upper F u s) :=
    measure_mono_null (fun _ hx ↦ le_antisymm hx.1.2 hx.2.2) (null_cut hu s)
  rw [← measureReal_union₀ (compact_upper hF u s).measurableSet.nullMeasurableSet hd
    (compact_lower hF u s).measure_lt_top.ne (compact_upper hF u s).measure_lt_top.ne]
  congr 1
  ext x
  simp only [lower, upper, mem_union, mem_inter_iff, mem_ofPred_eq, ← and_or_left,
    le_total, and_true]

private lemma continuous_lower {F : Set (Space n)} (hF : IsCompact F) {u : Space n}
    (hu : ‖u‖ = 1) : Continuous (fun s ↦ volume.real (lower F u s)) := by
  have hm (s : ℝ) := (compact_lower hF u s).measurableSet
  simp_rw [← integral_indicator_one (μ := volume) (hm _)]
  refine continuous_iff_continuousAt.mpr fun s ↦ continuousAt_of_dominated
    (bound := F.indicator (fun _ ↦ (1 : ℝ))) (Eventually.of_forall fun t ↦
      (measurable_one.indicator (hm t)).aestronglyMeasurable) ?_ ?_ ?_
  · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ F <;> by_cases ht : ⟪u, x⟫ ≤ t <;> simp [lower, hx, ht]
  · exact (integrableOn_const hF.measure_lt_top.ne).integrable_indicator hF.measurableSet
  · filter_upwards [ae_iff.mpr (show volume {x | ¬ ⟪u, x⟫ ≠ s} = 0 by
      simpa using null_cut hu s)] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine (continuousAt_const (y := F.indicator (1 : Space n → ℝ) x)).congr ?_
      filter_upwards [lt_mem_nhds h] with t ht
      by_cases hF' : x ∈ F <;> simp [lower, hF', ht.le]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with t ht
      simp [lower, not_le.mpr ht]

private lemma mono_lower {F : Set (Space n)} (hF : IsCompact F) (u : Space n) :
    Monotone (fun s ↦ volume.real (lower F u s)) := by
  intro a b hab
  exact measureReal_mono (fun _ hx ↦ ⟨hx.1, le_trans hx.2 hab⟩)
    (compact_lower hF u b).measure_lt_top.ne

private lemma exists_cut {F : Set (Space n)} (hF : IsCompact F) {u : Space n}
    (hu : ‖u‖ = 1) {p : ℝ} (hp : 0 < p) (hpF : p < volume.real F) :
    ∃ s, volume.real (lower F u s) = p := by
  have hne : F.Nonempty := nonempty_of_measure_ne_zero (μ := volume) (by
    intro h; simp [measureReal_def, h] at hpF; exact hpF.not_ge hp.le)
  have hc : Continuous (fun x ↦ ⟪u, x⟫) := continuous_const.inner continuous_id
  obtain ⟨a, ha, hmin⟩ := hF.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hF.exists_isMaxOn hne hc.continuousOn
  have hl : lower F u (⟪u, a⟫ - 1) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (show ⟪u, a⟫ - 1 < ⟪u, x⟫ from (sub_lt_self _ one_pos).trans_le (hmin hx.1)).not_ge hx.2
  have hr : lower F u ⟪u, b⟫ = F :=
    inter_eq_left.mpr fun _ hx ↦ hmax hx
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc
    (show ⟪u, a⟫ - 1 ≤ ⟪u, b⟫ from (sub_le_self _ zero_le_one).trans (hmax ha))
    (continuous_lower hF hu).continuousOn (show p ∈ Icc _ _ from
      ⟨by simpa [hl] using hp.le, by simpa [hr] using hpF.le⟩)
  exact ⟨s, hs⟩

private lemma split_expansion {F B : Set (Space n)} (hF : IsCompact F) (hB : IsCompact B)
    {u : Space n} (hu : ‖u‖ = 1) (s v x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (lower F u x + t • lower B u v) +
      volume.real (upper F u (x + t * (v - s)) + t • upper B u s) ≤
      volume.real (F + t • B) := by
  have h₁ : lower F u x + t • lower B u v ⊆ lower (F + t • B) u (x + t * v) := by
    rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨⟨a, ha.1, t • b, ⟨b, hb.1, rfl⟩, rfl⟩, ?_⟩
    change ⟪u, a + t • b⟫ ≤ x + t * v
    rw [inner_add_right, real_inner_smul_right]
    exact add_le_add ha.2 (mul_le_mul_of_nonneg_left hb.2 ht)
  have h₂ : upper F u (x + t * (v - s)) + t • upper B u s ⊆
      upper (F + t • B) u (x + t * v) := by
    rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨⟨a, ha.1, t • b, ⟨b, hb.1, rfl⟩, rfl⟩, ?_⟩
    change x + t * v ≤ ⟪u, a + t • b⟫
    rw [inner_add_right, real_inner_smul_right]
    calc x + t * v = x + t * (v - s) + t * s := by ring
         _ ≤ _ := add_le_add ha.2 (mul_le_mul_of_nonneg_left hb.2 ht)
  have hC := hF.add (hB.smul t)
  exact (add_le_add (measureReal_mono h₁ (compact_lower hC u _).measure_lt_top.ne)
    (measureReal_mono h₂ (compact_upper hC u _).measure_lt_top.ne)).trans_eq
      (split_volume hC hu _)

private lemma slab_arithmetic {a c p d w M e t : ℝ} (hn : 0 < n) (ha : p ≤ a)
    (ha' : a ≤ p + w) (hc : M - (p + w) ≤ c) (hc' : c ≤ M - p) (hp : 0 < p)
    (hw : w ≤ e * d) (hd : d ≤ e * p) (he : 0 ≤ e) (he' : e ≤ 1) (ht : 0 ≤ t)
    (hd' : 0 < d) (hp' : p + w < M)
    (hexp : a + t * (n * a * ((p + d) / a) ^ (n : ℝ)⁻¹) +
      (c + t * (n * c * ((M - p) / c) ^ (n : ℝ)⁻¹)) ≤ M + t * (n * M + e * d)) :
    t * ((1 - (n + 3 : ℝ) * e) * d) ≤ M - c - a := by
  have hap := hp.trans_le ha
  have hcp := (sub_pos.mpr hp').trans_le hc
  have hw' : w ≤ d := hw.trans (mul_le_of_le_one_left hd'.le he')
  have hb : a ≤ p + d := by linarith
  have hg := root_gain (n := n) hap hb (show p + d ≤ (1 + e) * a by nlinarith)
    (Real.one_le_rpow ((one_le_div hap).mpr hb) (show 0 ≤ (n : ℝ)⁻¹ by positivity)) (by
      rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne', mul_div_cancel₀ _ hap.ne'])
  have h₁ : (n : ℝ) * a + (1 - 2 * e) * d ≤ n * a * ((p + d) / a) ^ (n : ℝ)⁻¹ := by
    apply le_trans _ hg
    nlinarith only [hw, ha', mul_le_mul_of_nonneg_left ha he]
  have h₂ := le_mul_of_one_le_right (show 0 ≤ (n : ℝ) * c by positivity)
    (Real.one_le_rpow ((one_le_div hcp).mpr hc') (show 0 ≤ (n : ℝ)⁻¹ by positivity))
  have h₃ : (n : ℝ) * (M - e * d) ≤ n * a + n * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₄ : (n : ℝ) * (M - e * d) + (1 - 2 * e) * d ≤
      n * a * ((p + d) / a) ^ (n : ℝ)⁻¹ + n * c * ((M - p) / c) ^ (n : ℝ)⁻¹ := by
    linarith only [h₁, h₂, h₃]
  linarith only [hexp, mul_le_mul_of_nonneg_left h₄ ht]

private lemma slab_bound (hn : 0 < n) {F B : Set (Space n)} (hF : IsCompact F)
    (hB : IsCompact B) (hM : volume.real B = volume.real F) {u : Space n} (hu : ‖u‖ = 1)
    {p d w e t s v x : ℝ} (hp : 0 < p) (hw : w ≤ e * d) (hd : d ≤ e * p)
    (he : 0 ≤ e) (he' : e ≤ 1) (ht : 0 ≤ t) (hd' : 0 < d) (hp' : p + w < volume.real F)
    (hs : volume.real (lower B u s) = p) (hv : volume.real (lower B u v) = p + d)
    (hx : p ≤ volume.real (lower F u x))
    (hy : volume.real (lower F u (x + t * (v - s))) ≤ p + w)
    (hexp : volume.real (F + t • B) ≤ volume.real F + t * (n * volume.real F + e * d)) :
    t * ((1 - (n + 3 : ℝ) * e) * d) ≤
      volume.real (lower F u (x + t * (v - s))) - volume.real (lower F u x) := by
  let y := x + t * (v - s)
  have hsv : s < v := by
    by_contra! h
    linarith [show volume.real (lower B u v) ≤ volume.real (lower B u s) from mono_lower hB u h]
  have hxy : volume.real (lower F u x) ≤ volume.real (lower F u y) :=
    mono_lower hF u (le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr hsv.le)))
  have hsu : volume.real (upper B u s) = volume.real F - p := by
    linarith only [split_volume hB hu s, hs, hM]
  have hfy := split_volume hF hu y
  have h₁ := expansion hn (compact_lower hF u x) (compact_lower hB u v)
    (hp.trans_le hx) (by rw [hv]; positivity) ht
  have h₂ := expansion hn (compact_upper hF u y) (compact_upper hB u s)
    (by change volume.real (lower F u y) ≤ _ at hy; linarith only [hp', hy, hfy])
    (by linarith only [hp, hx, hxy, hy, hp', hsu]) ht
  rw [hv] at h₁
  rw [hsu] at h₂
  have h := (add_le_add h₁ h₂).trans ((split_expansion hF hB hu s v x ht).trans hexp)
  have hfinal := slab_arithmetic hn hx (hxy.trans hy) (by linarith only [hy, hfy])
    (by linarith only [hx, hxy, hfy]) hp hw hd he he' ht hd' hp' h
  linarith only [hfinal, hfy]

/-- Pack consecutive slabs in the projected interval and let their width tend to zero. -/
private lemma pack_slabs {P : ℝ → ℝ} (hm : Monotone P) {a b r g : ℝ}
    (hab : a ≤ b) (hr : 0 < r) (hg : 0 < g)
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, a ≤ x → x + t * r ≤ b →
      t * g ≤ P (x + t * r) - P x) :
    (b - a) * g ≤ (P b - P a) * r := by
  have htend : Tendsto (fun t : ℝ ↦ (b - a - t * r) * g) (𝓝[>] 0) (𝓝 ((b - a) * g)) := by
    have hc : Continuous (fun t : ℝ ↦ (b - a - t * r) * g) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto_of_frequently htend
  refine (h.and_eventually self_mem_nhdsWithin).mono ?_
  rintro t ⟨hstep, ht : 0 < t⟩
  have htr := mul_pos ht hr
  let k := ⌊(b - a) / (t * r)⌋₊
  have hk : (k : ℝ) * (t * r) ≤ b - a :=
    (le_div_iff₀ htr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) htr.le))
  have hk' : b - a < ((k : ℝ) + 1) * (t * r) :=
    (div_lt_iff₀ htr).mp (Nat.lt_floor_add_one _)
  have hsum (i : ℕ) (hi : i ≤ k) : i * (t * g) ≤ P (a + i * (t * r)) - P a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) htr.le).trans hk
      push_cast at hi' ⊢
      have hinc := hstep (a + i * (t * r)) (le_add_of_nonneg_right (by positivity))
        (by linarith)
      rw [show a + (i + 1 : ℝ) * (t * r) = a + i * (t * r) + t * r by ring]
      linarith only [ih (Nat.le_of_succ_le hi), hinc]
  calc
    _ ≤ (k * (t * g)) * r := by linarith only [mul_lt_mul_of_pos_right hk' hg]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hsum k le_rfl).trans
      (sub_le_sub (hm (show a + k * (t * r) ≤ b by linarith)) le_rfl)) hr.le

private lemma quantile_step (hn : 0 < n) {F B : Set (Space n)} (hF : IsCompact F)
    (hB : IsCompact B) (hM : volume.real B = volume.real F) {u : Space n} (hu : ‖u‖ = 1)
    {p d w e s v x y : ℝ} (hp : 0 < p) (hw : w ≤ e * d) (hd : d ≤ e * p)
    (he : 0 ≤ e) (he' : e ≤ 1) (hg : 0 < 1 - (n + 3 : ℝ) * e)
    (hd' : 0 < d) (hw' : 0 < w) (hp' : p + w < volume.real F)
    (hs : volume.real (lower B u s) = p) (hv : volume.real (lower B u v) = p + d)
    (hx : volume.real (lower F u x) = p) (hy : volume.real (lower F u y) = p + w)
    (hexp : ∃ᶠ t in 𝓝[>] (0 : ℝ), volume.real (F + t • B) ≤
      volume.real F + t * (n * volume.real F + e * d)) :
    (y - x) * ((1 - (n + 3 : ℝ) * e) * d) ≤ w * (v - s) := by
  have hsv : s < v := by
    by_contra! h
    linarith [show volume.real (lower B u v) ≤ volume.real (lower B u s) from mono_lower hB u h]
  have hxy : x ≤ y := by
    by_contra! h
    linarith [show volume.real (lower F u y) ≤ volume.real (lower F u x) from mono_lower hF u h.le]
  rw [← show volume.real (lower F u y) - volume.real (lower F u x) = w by
    rw [hy, hx]; ring]
  apply pack_slabs (mono_lower hF u) hxy (sub_pos.mpr hsv) (mul_pos hg hd')
  refine (hexp.and_eventually self_mem_nhdsWithin).mono ?_
  rintro t ⟨ht, ht' : 0 < t⟩ a ha hb
  exact slab_bound hn hF hB hM hu hp hw hd he he' ht'.le hd' hp' hs hv
    (hx.ge.trans (mono_lower hF u ha)) ((mono_lower hF u hb).trans hy.le) ht

private def window (b : ℝ → ℝ) (m : ℕ) (w p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, b (p + i * w)

private lemma window_step (b : ℝ → ℝ) (m : ℕ) (w p : ℝ) :
    window b m w (p + w) - window b m w p = b (p + m * w) - b p := by
  unfold window
  rw [← Finset.sum_sub_distrib]
  have h := Finset.sum_range_sub (fun i : ℕ ↦ b (p + i * w)) m
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [show p + w + (i : ℝ) * w = p + (i + 1 : ℝ) * w by ring]

private lemma project_bound (hn : 0 < n) {F B : Set (Space n)} (hF : IsCompact F)
    (hB : IsCompact B) (hM : volume.real B = volume.real F) {u : Space n} (hu : ‖u‖ = 1)
    {d w e T r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hg : 0 < 1 - (n + 3 : ℝ) * e)
    (hd : 0 < d) (hw : 0 < w) (hwd : w ≤ e * d) {m : ℕ} (hm : m * w = d)
    {b : ℝ → ℝ} (hb : ∀ q, 0 < q → q < volume.real F →
      volume.real (lower B u (b q)) = q ∧ b q ≤ r)
    (hT : volume.real (lower F u T) = volume.real F - 2 * d)
    (hexp : ∃ᶠ t in 𝓝[>] (0 : ℝ), volume.real (F + t • B) ≤
      volume.real F + t * (n * volume.real F + e * d))
    {p x : ℝ} (hp : 0 < p) (hpd : d ≤ e * p) (hp' : p ≤ volume.real F - d)
    (hx : volume.real (lower F u x) = p) :
    (T - x) * (1 - (n + 3 : ℝ) * e) * m ≤ m * r - window b m w p := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((volume.real F - 2 * d - p) / w)
  replace hk := (div_lt_iff₀ hw).mp hk
  induction k generalizing p x
  all_goals
    by_cases hcase : volume.real F - 2 * d < p
    · have hTx : T ≤ x := by
        by_contra! h
        linarith [show volume.real (lower F u x) ≤ volume.real (lower F u T) from
          mono_lower hF u h.le]
      apply le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hTx) hg.le) (Nat.cast_nonneg _))
      apply sub_nonneg.mpr
      calc
        _ ≤ ∑ _i ∈ Finset.range m, r := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Finset.mem_range.mp hi)) hw
          exact (hb _ (by positivity) (by linarith)).2
        _ = _ := by simp
  · simp at hk; linarith
  · rename_i k ih
    have hwd' := hwd.trans (mul_le_of_le_one_left hd.le he')
    have hpw : p + w < volume.real F := by linarith
    obtain ⟨y, hy⟩ := exists_cut hF hu (add_pos hp hw) hpw
    have hxy := quantile_step hn hF hB hM hu hp hwd hpd he he' hg hd hw hpw
      (hb p hp (by linarith)).1 (hb (p + d) (by positivity) (by linarith)).1 hx hy hexp
    have hnext := ih (add_pos hp hw) (by nlinarith) (by linarith) hy (by push_cast at hk; linarith)
    have hs := window_step b m w p
    rw [← hm] at hxy
    apply le_of_mul_le_mul_right _ hw
    linarith only [hxy, congrArg (fun z : ℝ ↦ w * z) hs, mul_le_mul_of_nonneg_left hnext hw.le]

/-- Shift a *window* of quantiles instead of differentiating a quantile function. The
window telescopes, so the result is independent of the number of steps. -/
private lemma projected_cdf (hn : 0 < n) {F B : Set (Space n)} (hF : IsCompact F)
    (hB : IsCompact B) (hM : volume.real B = volume.real F) {u : Space n} (hu : ‖u‖ = 1)
    {d e T r : ℝ} (he : 0 < e) (he' : e ≤ 1) (hg : 0 < 1 - (n + 3 : ℝ) * e)
    (hd : 0 < d) (hd' : d ≤ e * (e * volume.real F)) (hdM : e * volume.real F < volume.real F - d)
    (hr : ∀ z ∈ B, ⟪u, z⟫ ≤ r)
    (hT : volume.real (lower F u T) = volume.real F - 2 * d)
    (hexp : ∃ᶠ t in 𝓝[>] (0 : ℝ), volume.real (F + t • B) ≤
      volume.real F + t * (n * volume.real F + e * d)) (y : ℝ) :
    volume.real (lower F u y) ≤
      volume.real (lower B u (r - (T - y) * (1 - (n + 3 : ℝ) * e))) + e * volume.real F := by
  let s := r - (T - y) * (1 - (n + 3 : ℝ) * e)
  have hqp (q : ℝ) : ∃ t, 0 < q → q < volume.real F →
      volume.real (lower B u t) = q ∧ t ≤ r := by
    by_cases h : 0 < q ∧ q < volume.real F
    · obtain ⟨t, ht⟩ := exists_cut hB hu h.1 (hM.symm ▸ h.2)
      refine ⟨t, fun _ _ ↦ ⟨ht, ?_⟩⟩
      by_contra! htr
      have htB : lower B u t = B := inter_eq_left.mpr fun z hz ↦ (hr z hz).trans htr.le
      rw [htB, hM] at ht
      exact h.2.ne ht.symm
    · exact ⟨r, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩
  choose b hb using hqp
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / e)
  have hm' : 0 < (m : ℝ) := (by positivity : 0 < 1 / e).trans hm
  let w := d / m
  have hw : 0 < w := by unfold w; positivity
  have hmw : (m : ℝ) * w = d := mul_div_cancel₀ _ hm'.ne'
  have hwd : w ≤ e * d := by
    rw [← hmw, ← mul_assoc]
    exact le_mul_of_one_le_left hw.le (by linarith [(div_lt_iff₀ he).mp hm])
  by_contra! hf
  change volume.real (lower B u s) + e * volume.real F < _ at hf
  have hF' := measureReal_mono (μ := volume) (show lower F u y ⊆ F from inter_subset_left)
    hF.measure_lt_top.ne
  have heF := mul_nonneg he.le (show 0 ≤ volume.real F from measureReal_nonneg)
  have hdF : d ≤ e * volume.real F := hd'.trans (mul_le_of_le_one_left heF he')
  have hb' : 0 ≤ volume.real (lower B u s) := measureReal_nonneg
  obtain ⟨p, h₁, h₂⟩ := exists_between (show max (volume.real (lower B u s)) (e * volume.real F) <
    min (volume.real (lower F u y)) (volume.real F - d) by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; constructor <;> constructor <;> linarith)
  obtain ⟨hs, hep⟩ := max_lt_iff.mp h₁
  obtain ⟨hpy, hp'⟩ := lt_min_iff.mp h₂
  have hp := heF.trans_lt hep
  obtain ⟨x, hx⟩ := exists_cut hF hu hp (by linarith)
  have hxy : x < y := lt_of_not_ge fun hy ↦
    hpy.not_ge ((mono_lower hF u hy).trans hx.le)
  have hwin : m * s ≤ window b m w p := by
    calc
      _ = ∑ _i ∈ Finset.range m, s := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Finset.mem_range.mp hi)) hw
        have hi₀ : 0 ≤ (i : ℝ) * w := by positivity
        have hbi := (hb (p + i * w) (by positivity) (by linarith)).1
        by_contra! h
        have hle := (mono_lower hB u h.le).trans_eq (rfl : volume.real (lower B u s) = _)
        linarith only [hle, hbi, hi₀, hs]
  have hproj := project_bound hn hF hB hM hu he.le he' hg hd hw hwd hmw hb hT hexp hp
    (hd'.trans (mul_le_mul_of_nonneg_left hep.le he.le)) hp'.le hx
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (show T - y < T - x by linarith) hg) hm'
  dsimp [s] at hwin
  linarith only [hproj, hlt, hwin]

private lemma norm_projection {u z : Space n} {r : ℝ} (hu : ‖u‖ = 1)
    (hz : z ∈ closedBall (0 : Space n) r) : |⟪u, z⟫| ≤ r := by
  have h := abs_real_inner_le_norm u z
  rw [hu, one_mul] at h
  exact h.trans (by simpa using hz)

private lemma projection_integral (u : Space n) (r : ℝ) :
    ∫ z in closedBall (0 : Space n) r, ⟪u, z⟫ = 0 := by
  let f := (closedBall (0 : Space n) r).indicator (fun z ↦ ⟪u, z⟫)
  have hf : (fun z ↦ f (-z)) = fun z ↦ -f z := by
    funext z
    by_cases hz : ‖z‖ ≤ r <;> simp [f, mem_closedBall, hz]
  rw [← integral_indicator measurableSet_closedBall]
  have h := integral_neg_eq_self f volume
  rw [hf, integral_neg] at h
  change (∫ z, f z) = 0
  linarith

private lemma midpoint_bound {E F : Set (Space n)} (hE : IsCompact E) (hF : IsCompact F)
    (hconv : Convex ℝ E) (hEF : E ⊆ F) (u : Space n) {T r g a d : ℝ} (hg : 0 < g)
    (hl : volume.real (lower F u (T - 2 * r / g)) ≤ a)
    (hT : volume.real (upper F u T) = 2 * d)
    (ha : a < (2⁻¹ : ℝ) ^ n * (volume.real E - 2 * d)) :
    ∀ z ∈ E, (T - ⟪u, z⟫) * g ≤ 4 * r := by
  intro z hz
  by_contra! h
  have hsub : (2⁻¹ : ℝ) • (z +ᵥ lower E u T) ⊆ lower F u (T - 2 * r / g) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change (2⁻¹ : ℝ) • (z + y) ∈ _
    refine ⟨hEF (by simpa [midpoint_eq_smul_add] using hconv.midpoint_mem hz hy.1), ?_⟩
    change ⟪u, (2⁻¹ : ℝ) • (z + y)⟫ ≤ _
    rw [real_inner_smul_right, inner_add_right, le_sub_comm, div_le_iff₀ hg]
    linarith only [h, mul_le_mul_of_nonneg_right (show ⟪u, y⟫ ≤ T from hy.2) hg.le]
  have h₁ := measureReal_mono (μ := volume) hsub (compact_lower hF u _).measure_lt_top.ne
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    finrank_euclideanSpace_fin, measure_vadd, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h₁
  have ht : volume.real E - 2 * d ≤ volume.real (lower E u T) := by
    rw [← hT, sub_le_iff_le_add]
    have hsub' : E ⊆ lower E u T ∪ upper F u T := by
      intro y hy
      exact (le_total ⟪u, y⟫ T).imp (fun h' ↦ ⟨hy, h'⟩) (fun h' ↦ ⟨hEF hy, h'⟩)
    exact (measureReal_mono hsub'
      ((compact_lower hE u T).union (compact_upper hF u T)).measure_lt_top.ne).trans
      (measureReal_union_le _ _)
  exact ha.not_ge ((mul_le_mul_of_nonneg_left ht (by positivity)).trans (h₁.trans hl))

private lemma layer {F : Set (Space n)} (hF : IsCompact F) {u : Space n} {T g R : ℝ}
    (hg : 0 < g) (hR : 0 ≤ R) (h : ∀ z ∈ F, (T - ⟪u, z⟫) * g ≤ R) :
    (∫ z in F, max ((T - ⟪u, z⟫) * g) 0) =
      ∫ t in Ioc 0 R, volume.real (lower F u (T - t / g)) := by
  have hi : IntegrableOn (fun z ↦ max ((T - ⟪u, z⟫) * g) 0) F volume :=
    ContinuousOn.integrableOn_compact hF (by fun_prop)
  rw [hi.integral_eq_integral_Ioc_meas_le (M := R)
    (Eventually.of_forall fun z ↦ le_max_right _ _)
    ((ae_restrict_mem hF.measurableSet).mono fun z hz ↦ max_le (h z hz) hR)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [measureReal_restrict_apply (isClosed_le continuous_const (by fun_prop)).measurableSet,
    inter_comm]
  congr 1
  ext z
  simp only [lower, mem_inter_iff, mem_ofPred_eq, le_max_iff, not_le.mpr ht.1, or_false,
    ← div_le_iff₀ hg, le_sub_comm]

private lemma mean_bound {E : Set (Space n)} (hE : IsCompact E) {u : Space n} (hu : ‖u‖ = 1)
    {T r g a : ℝ} (hr : 0 < r) (hg : 0 < g) (h : ∀ z ∈ E, (T - ⟪u, z⟫) * g ≤ 4 * r)
    (hc : ∀ s, volume.real (lower E u s) ≤
      volume.real (lower (closedBall 0 r) u (r - (T - s) * g)) + a) :
    (volume.real E * T - ⟪u, ∫ z in E, z⟫) * g ≤
      volume.real (closedBall (0 : Space n) r) * r + 4 * r * a := by
  let B := closedBall (0 : Space n) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hj : IntegrableOn (fun z ↦ ⟪u, z⟫) E volume :=
    ContinuousOn.integrableOn_compact hE (by fun_prop)
  have hl : IntegrableOn (fun z ↦ ⟪u, z⟫) B volume :=
    ContinuousOn.integrableOn_compact hB (by fun_prop)
  have hr' : 0 ≤ 4 * r := by positivity
  have hsym : (∫ t in Ioc 0 (4 * r), volume.real (lower B u (r - t))) = volume.real B * r := by
    have hk := layer hB (u := u) (T := r) one_pos hr' (fun z hz ↦ by
      linarith [(abs_le.mp (norm_projection hu hz)).1])
    simp only [mul_one, div_one] at hk
    rw [← hk]
    calc
      _ = ∫ z in B, (r - ⟪u, z⟫) := by
        refine setIntegral_congr_fun hB.measurableSet fun z hz ↦ ?_
        exact max_eq_left (sub_nonneg.mpr (abs_le.mp (norm_projection hu hz)).2)
      _ = _ := by
        rw [integral_sub (integrableOn_const hB.measure_lt_top.ne) hl, setIntegral_const,
          projection_integral, sub_zero, smul_eq_mul]
  have hi : IntegrableOn (fun t ↦ volume.real (lower B u (r - t))) (Ioc 0 (4 * r)) volume := by
    have hm : Antitone (fun t ↦ volume.real (lower B u (r - t))) :=
      fun _ _ hst ↦ mono_lower hB u (by linarith)
    exact hm.intervalIntegrable.1
  have hcst : IntegrableOn (fun _ ↦ a) (Ioc 0 (4 * r)) volume :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  calc
    _ = ∫ z in E, (T - ⟪u, z⟫) * g := by
      have hid : IntegrableOn (fun z ↦ z) E volume :=
        ContinuousOn.integrableOn_compact hE continuousOn_id
      rw [integral_mul_const, integral_sub (integrableOn_const hE.measure_lt_top.ne) hj,
        setIntegral_const, smul_eq_mul]
      rw [show (∫ z in E, ⟪u, z⟫) = ⟪u, ∫ z in E, z⟫ from (innerSL ℝ u).integral_comp_comm hid]
    _ ≤ ∫ z in E, max ((T - ⟪u, z⟫) * g) 0 := by
      exact setIntegral_mono_on (ContinuousOn.integrableOn_compact hE (by fun_prop))
        (ContinuousOn.integrableOn_compact hE (by fun_prop)) hE.measurableSet
        (fun _ _ ↦ le_max_left _ _)
    _ = _ := layer hE hg hr' h
    _ ≤ ∫ t in Ioc 0 (4 * r), (volume.real (lower B u (r - t)) + a) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hi.add hcst) (Eventually.of_forall fun t ↦ ?_)
      simpa only [sub_sub_cancel, div_mul_cancel₀ _ hg.ne'] using hc (T - t / g)
    _ = _ := by
      rw [integral_add hi hcst, hsym, setIntegral_const,
        Real.volume_real_Ioc, sub_zero, max_eq_left hr', smul_eq_mul]

/-- Let `E ⊆ F` be compact in real dimension `n > 0`, with `E` convex of volume `V > 0`
and `F` of volume `M` equal to that of the closed ball `B` of radius `r > 0`. Suppose
`0 < e ≤ 1`, `g = 1 - (n + 3)e > 0`, `0 < d ≤ e² M`, `e M < M - d`, and
`e M < 2^(-n) (V - 2 d)`. If `|F + t B| ≤ M + t (n M + e d)` for arbitrarily small
positive `t` and `R V g ≥ M r (1 + 4 e)`, there is a centre `c` such that, for every
unit `u`, the part of `F` with `⟪u, z - c⟫ ≥ R` has volume at most `2 d`. -/
public theorem projected_tail (hn : 0 < n) {E F : Set (EuclideanSpace ℝ (Fin n))}
    (hE : IsCompact E) (hF : IsCompact F) (hconv : Convex ℝ E) (hEF : E ⊆ F)
    (hV : 0 < volume.real E) {d e r R : ℝ} (hr : 0 < r)
    (hM : volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = volume.real F)
    (he : 0 < e) (he' : e ≤ 1) (hg : 0 < 1 - (n + 3 : ℝ) * e)
    (hd : 0 < d) (hd' : d ≤ e * (e * volume.real F)) (hdM : e * volume.real F < volume.real F - d)
    (ha : e * volume.real F < (2⁻¹ : ℝ) ^ n * (volume.real E - 2 * d))
    (hR : volume.real F * r + 4 * r * (e * volume.real F) ≤
      volume.real E * R * (1 - (n + 3 : ℝ) * e))
    (hexp : ∃ᶠ t in 𝓝[>] (0 : ℝ), volume.real (F + t • closedBall 0 r) ≤
      volume.real F + t * (n * volume.real F + e * d)) :
    ∃ c, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      volume.real (F ∩ {z | R ≤ ⟪u, z - c⟫}) ≤ 2 * d := by
  let c := (volume.real E)⁻¹ • ∫ z in E, z
  let g := 1 - (n + 3 : ℝ) * e
  let B := closedBall (0 : Space n) r
  have hB : IsCompact B := isCompact_closedBall _ _
  have hd₂ : 0 < volume.real F - 2 * d := by
    have heF := mul_nonneg he.le (show 0 ≤ volume.real F from measureReal_nonneg)
    linarith [hd'.trans (mul_le_of_le_one_left heF he')]
  refine ⟨c, fun u hu ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_cut hF hu hd₂ (by linarith)
  have hc := projected_cdf hn hF hB hM hu he he' hg hd hd' hdM
    (fun z hz ↦ (abs_le.mp (norm_projection hu hz)).2) hT hexp
  have huT : volume.real (upper F u T) = 2 * d := by
    linarith only [split_volume hF hu T, hT]
  have hz : volume.real (lower B u (-r)) = 0 := by
    rw [measureReal_eq_zero_iff (compact_lower hB u _).measure_lt_top.ne]
    exact measure_mono_null (fun z h ↦ le_antisymm h.2 (abs_le.mp (norm_projection hu h.1)).1)
      (null_cut hu (-r))
  have hT' := hc (T - 2 * r / g)
  change _ ≤ volume.real (lower B u (r - (T - (T - 2 * r / g)) * g)) + _ at hT'
  rw [sub_sub_cancel, div_mul_cancel₀ _ hg.ne', show r - 2 * r = -r by ring, hz, zero_add] at hT'
  have hb := midpoint_bound hE hF hconv hEF u hg hT' huT ha
  have hm := mean_bound hE hu hr hg hb (fun s ↦ le_trans (measureReal_mono
    (show lower E u s ⊆ lower F u s from fun _ H ↦ ⟨hEF H.1, H.2⟩)
    (compact_lower hF u s).measure_lt_top.ne) (hc s))
  rw [hM] at hm
  have hcen : volume.real E * ⟪u, c⟫ = ⟪u, ∫ z in E, z⟫ := by
    unfold c
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hTle : T ≤ R + ⟪u, c⟫ := by
    apply le_of_mul_le_mul_right _ hg
    apply le_of_mul_le_mul_left _ hV
    linarith only [hm.trans hR, congrArg (fun z : ℝ ↦ z * g) hcen]
  refine le_trans (measureReal_mono ?_ (compact_upper hF u T).measure_lt_top.ne) huT.le
  rintro z ⟨hzF, hzR⟩
  refine ⟨hzF, ?_⟩
  change R ≤ ⟪u, z - c⟫ at hzR
  rw [inner_sub_right] at hzR
  exact hTle.trans (le_sub_iff_add_le.mp hzR)

end MathlibExt.Analysis.AsymmetricCapacity
