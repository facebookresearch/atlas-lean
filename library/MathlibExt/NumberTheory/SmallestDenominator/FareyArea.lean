/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hyperbola sections of the Farey triangle

The Farey triangle consists of real pairs `(u, v)` with `0 < u ≤ 1` and `1 - u < v ≤ 1`.
For `t : ℝ`, the part of its vertical slice satisfying `u * v ≤ t` has length
`max (min 1 (t / u) - (1 - u)) 0`. Its integral over `u` is `hyperbolaArea t`.
-/

open Set MeasureTheory intervalIntegral

namespace Farey

@[expose] public section

/-- Area of the part of the unit Farey triangle below the hyperbola `u * v = t`. -/
noncomputable def hyperbolaArea (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, max (min 1 (t / u) - (1 - u)) 0

private noncomputable def slice (t u : ℝ) : ℝ := max (min 1 (t / u) - (1 - u)) 0

private lemma slice_eq_id {t u : ℝ} (hu : 0 < u) (hut : u ≤ t) : slice t u = u := by
  rw [slice, min_eq_left ((le_div_iff₀ hu).mpr (by simpa using hut))]
  simp [hu.le]

private lemma slice_eq_curve {t u : ℝ} (hu : 0 < u) (htu : t ≤ u) (h : u * (1 - u) ≤ t) :
    slice t u = t / u - (1 - u) := by
  rw [slice, min_eq_right ((div_le_iff₀ hu).mpr (by simpa using htu)), max_eq_left]
  exact sub_nonneg.mpr ((le_div_iff₀ hu).mpr (by rwa [mul_comm]))

private lemma slice_eq_zero {t u : ℝ} (hu : 0 < u) (h : t ≤ u * (1 - u)) : slice t u = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  exact (min_le_right _ _).trans ((div_le_iff₀ hu).mpr (by rwa [mul_comm]))

private lemma slice_int (t a b : ℝ) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (slice t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp [Real.volume_Ioc]))
  · exact (show Measurable (slice t) by unfold slice; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [min_le_left (1 : ℝ) (t / u), hu.2]) zero_le_one

private lemma int_slice_initial {t b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) :
    ∫ u in (0 : ℝ)..b, slice t u = b ^ 2 / 2 := by
  calc
    _ = ∫ u in (0 : ℝ)..b, u := integral_congr_uIoo fun u hu => by
      rw [uIoo_of_le hb] at hu
      exact slice_eq_id hu.1 (hu.2.le.trans hbt)
    _ = _ := by simp [integral_id]

private noncomputable def primitive (t u : ℝ) : ℝ := t * Real.log u - u + u ^ 2 / 2

private lemma int_slice_curve {t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hta : t ≤ a)
    (h : ∀ u ∈ Ioc a b, u * (1 - u) ≤ t) :
    ∫ u in a..b, slice t u = primitive t b - primitive t a := by
  have H (u : ℝ) (hu : u ∈ uIcc a b) : u ≠ 0 := by
    rw [uIcc_of_le hab] at hu
    exact (ha.trans_le hu.1).ne'
  calc
    _ = ∫ u in a..b, t / u - (1 - u) := integral_congr_uIoo fun u hu => by
      rw [uIoo_of_le hab] at hu
      exact slice_eq_curve (ha.trans hu.1) (hta.trans hu.1.le) (h u ⟨hu.1, hu.2.le⟩)
    _ = _ := by
      apply integral_eq_sub_of_hasDerivAt
      · intro u hu
        have hd := (((Real.hasDerivAt_log (H u hu)).const_mul t).sub (hasDerivAt_id' u)).add
          (((hasDerivAt_id' u).pow 2).div_const 2)
        apply hd.congr_deriv
        ring
      · apply ContinuousOn.intervalIntegrable
        exact (continuousOn_const.div continuousOn_id H).sub
          (continuousOn_const.sub continuousOn_id)

/-- For `t ≥ 1` the entire Farey triangle lies below the hyperbola. -/
theorem hyperbolaArea_of_one_le {t : ℝ} (ht : 1 ≤ t) : hyperbolaArea t = 1 / 2 := by
  simpa only [hyperbolaArea, slice, one_pow] using int_slice_initial zero_le_one ht

/-- Above the tangency threshold `1/4`, the hyperbola does not cross the sloping side of the
triangle. -/
theorem hyperbolaArea_middle {t : ℝ} (hl : 1 / 4 ≤ t) (ht : t ≤ 1) :
    hyperbolaArea t = t - 1 / 2 - t * Real.log t := by
  have hp : 0 < t := by linarith
  change (∫ u in (0 : ℝ)..1, slice t u) = _
  rw [← integral_add_adjacent_intervals (slice_int t 0 t hp.le ht) (slice_int t t 1 ht le_rfl),
    int_slice_initial hp.le le_rfl, int_slice_curve hp ht le_rfl (fun u _ => by
      nlinarith [sq_nonneg (u - 1 / 2)])]
  simp only [primitive, Real.log_one, mul_zero, one_pow]
  ring

/-- Below tangency, write `t = r * (1 - r)` with `r` the smaller root. The hyperbola lies
below the sloping side throughout the central interval from `r` to `1 - r`. -/
theorem hyperbolaArea_small {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) (h : t = r * (1 - r)) :
    hyperbolaArea t = t - r - 2 * t * Real.log (1 - r) := by
  have hb : 0 < 1 - r := by linarith
  have hp : 0 < t := h ▸ mul_pos hr hb
  have htr : t ≤ r := by nlinarith [sq_nonneg r]
  have hrb : r ≤ 1 - r := by linarith
  have hb₁ : 1 - r ≤ 1 := by linarith
  have hr₁ := hrb.trans hb₁
  have ht₁ := htr.trans hr₁
  have hmid : (∫ u in r..(1 - r), slice t u) = 0 := by
    calc
      _ = ∫ _ in r..(1 - r), (0 : ℝ) := integral_congr_uIoo fun u hu => by
        rw [uIoo_of_le hrb] at hu
        apply slice_eq_zero (hr.trans hu.1)
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.1.le) (sub_nonneg.mpr hu.2.le)]
      _ = _ := by simp
  change (∫ u in (0 : ℝ)..1, slice t u) = _
  rw [← integral_add_adjacent_intervals (slice_int t 0 t hp.le ht₁) (slice_int t t 1 ht₁ le_rfl),
    ← integral_add_adjacent_intervals (slice_int t t r htr hr₁) (slice_int t r 1 hr₁ le_rfl),
    ← integral_add_adjacent_intervals (slice_int t r (1 - r) hrb hb₁)
      (slice_int t (1 - r) 1 hb₁ le_rfl), int_slice_initial hp.le le_rfl, hmid,
    int_slice_curve hp htr le_rfl (fun u hu => by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr (hu.2.trans hrb))]),
    int_slice_curve hb hb₁ (htr.trans hrb) (fun u hu => by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hrb.trans hu.1.le)) (sub_nonneg.mpr hu.1.le)])]
  simp only [primitive, Real.log_one, mul_zero, one_pow]
  rw [show Real.log t = Real.log r + Real.log (1 - r) by rw [h, Real.log_mul hr.ne' hb.ne']]
  ring

/-- The Farey triangle, excluding its sloping and left boundaries. -/
def denominatorTriangle : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioc (1 - p.1) 1}

/-- The Farey triangle is a measurable subset of the unit square. -/
theorem measurableSet_denominatorTriangle : MeasurableSet denominatorTriangle := by
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- The Farey triangle has finite Lebesgue measure. -/
theorem denominatorTriangle_measure_ne_top : volume denominatorTriangle ≠ ⊤ := by
  apply measure_ne_top_of_subset (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  · intro p hp
    exact ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨by linarith [hp.2.1, hp.1.2], hp.2.2⟩⟩
  · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

/-- Integrating the vertical sections computes the area measured in the plane. -/
theorem volume_denominatorTriangle_below (t : ℝ) :
    volume.real (denominatorTriangle ∩ {p : ℝ × ℝ | p.1 * p.2 ≤ t}) = hyperbolaArea t := by
  classical
  let S := denominatorTriangle ∩ {p : ℝ × ℝ | p.1 * p.2 ≤ t}
  have hm : MeasurableSet S := measurableSet_denominatorTriangle.inter
    (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const)
  have hf : volume S ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left denominatorTriangle_measure_ne_top
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  change volume.real S = _
  rw [← integral_indicator_one hm, Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod _ hi,
    hyperbolaArea, integral_of_le zero_le_one, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  have sect : (fun v : ℝ => S.indicator (1 : ℝ × ℝ → ℝ) (u, v)) =
      (Prod.mk u ⁻¹' S).indicator 1 := rfl
  change (∫ v : ℝ, S.indicator 1 (u, v)) = _
  rw [sect, integral_indicator_one (measurable_prodMk_left hm)]
  by_cases hu : u ∈ Ioc (0 : ℝ) 1
  · have he : Prod.mk u ⁻¹' S = Ioc (1 - u) (min 1 (t / u)) := by
      ext v
      change ((u ∈ Ioc 0 1 ∧ v ∈ Ioc (1 - u) 1) ∧ u * v ≤ t) ↔ _
      simp only [hu, true_and, mem_Ioc, le_min_iff, le_div_iff₀ hu.1, mul_comm v u, and_assoc]
    rw [he, Real.volume_real_Ioc, indicator_of_mem hu]
  · have he : Prod.mk u ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hu h.1.1
    rw [he, measureReal_empty, indicator_of_notMem hu]

end

end Farey
