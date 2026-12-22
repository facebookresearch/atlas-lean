/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
import Mathlib.Probability.Distributions.Exponential

/-! # Checks for the finite-window coalescence-time experiment -/

public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS (cumRate)
open MathlibExt.InformationTheory.MeasurePinsker (testError)
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.AncientSizeChange

noncomputable section

private def w : Window :=
  ⟨fun _ => 1, 0, 1, 1, 2, by simp, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- The background scale stays one even when the alternative changes size at the present.
example : w.history w.b 0 = 2 ∧ w.history w.b 1 = 1 := by norm_num [Window.history, w]

example : 0 < w.windowFactor := by
  have hx : 1 < √(2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have he : Real.exp (-(3 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsq : 0 < (1 - √(2 : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)
  convert mul_pos (sub_pos.mpr he) (div_pos hsq (by norm_num : (0 : ℝ) < 3)) using 1
  norm_num [Window.windowFactor, w]

example (v : Window) (hab : v.a = v.b) : v.windowFactor = 0 := by
  simp [Window.windowFactor, hab]

-- A unit-rate exponential, slowed by a factor of two until time one and unchanged afterwards.
private def clock (x : ℝ) : ℝ := if x ≤ 1 / 2 then 2 * x else x + 1 / 2

private theorem clock_measurable : Measurable clock :=
  Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id) (measurable_id.add_const _)

private def baseLaw := expMeasure 1

private instance : IsProbabilityMeasure baseLaw := isProbabilityMeasure_expMeasure (by norm_num)

private def alteredLaw := baseLaw.map clock

private instance : IsProbabilityMeasure alteredLaw :=
  (Measure.isProbabilityMeasure_map_iff clock_measurable.aemeasurable).mpr inferInstance

private lemma base_tail (t : ℝ) (ht : 0 ≤ t) : baseLaw.real (Ioi t) = Real.exp (-t) := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  simp [baseLaw, cdf_expMeasure_eq (by norm_num : 0 < (1 : ℝ)), ht]

-- Both hypotheses of the testing statement are simultaneously inhabited by distinct laws.
private theorem base_isPairTimeLaw : IsPairTimeLaw (w.history w.a) baseLaw := by
  have hN : w.history w.a = fun _ => 1 := by funext x; simp [Window.history, w]
  rw [hN]
  constructor
  · intros
    simp
  · intro t ht
    simpa [cumRate] using base_tail t ht

private lemma depth_alt (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun x => (w.history w.b x)⁻¹) volume 0 t ∧
    cumRate (w.history w.b) t = if t ≤ 1 then t / 2 else t - 1 / 2 := by
  let f := fun x => (w.history w.b x)⁻¹
  have early (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
      IntervalIntegrable f volume 0 s ∧ (∫ x in (0 : ℝ)..s, f x) = s / 2 := by
    have hh : (Ioo 0 s).EqOn f (fun _ => (2 : ℝ)⁻¹) := by
      intro x hx
      simp [f, Window.history, w, hx.1.le, hx.2.trans_le hs]
    refine ⟨intervalIntegrable_const.congr_uIoo (g := f) (by
      rw [uIoo_of_le hs0]; exact hh.symm), ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hs0 hh, intervalIntegral.integral_const]
    simp [div_eq_mul_inv]
  by_cases ht1 : t ≤ 1
  · simpa [cumRate, ht1] using early t ht ht1
  · have ht1' : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    have hh : (Ioo 1 t).EqOn f (fun _ => (1 : ℝ)) := by
      intro x hx
      simp [f, Window.history, w, not_lt.mpr hx.1.le]
    have hlate : IntervalIntegrable f volume 1 t := intervalIntegrable_const.congr_uIoo (by
      rw [uIoo_of_le ht1']; exact hh.symm)
    obtain ⟨hfirst, hi⟩ := early 1 (by norm_num) le_rfl
    refine ⟨hfirst.trans hlate, ?_⟩
    change (∫ x in (0 : ℝ)..t, f x) = _
    simp only [ht1, ite_false]
    rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hlate, hi,
      intervalIntegral.integral_congr_Ioo_of_le ht1' hh, intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring

private theorem altered_isPairTimeLaw : IsPairTimeLaw (w.history w.b) alteredLaw := by
  refine ⟨fun t ht => (depth_alt t ht).1, ?_⟩
  intro t ht
  let d := if t ≤ 1 then t / 2 else t - 1 / 2
  have hd : 0 ≤ d := by dsimp [d]; split_ifs <;> linarith
  have hpre : clock ⁻¹' Ioi t = Ioi d := by
    ext x
    change t < (if x ≤ 1 / 2 then 2 * x else x + 1 / 2) ↔ d < x
    dsimp [d]
    split_ifs <;> constructor <;> intro <;> linarith
  rw [show alteredLaw.real (Ioi t) = baseLaw.real (Ioi d) by
    simp only [alteredLaw, Measure.real, Measure.map_apply clock_measurable measurableSet_Ioi,
      hpre],
    base_tail d hd, (depth_alt t ht).2]

private theorem distinct_laws : baseLaw ≠ alteredLaw := by
  intro h
  have h₁ := base_tail 1 (by norm_num)
  have h₂ := altered_isPairTimeLaw.survival 1 (by norm_num)
  rw [(depth_alt 1 (by norm_num)).2] at h₂
  rw [h] at h₁
  have := Real.exp_injective (h₁.symm.trans h₂)
  norm_num at this

-- Survival is strict: a coalescence at the cutoff is not counted.
example : (![0, 1, 2] : Fin 3 → ℝ) ∈ countEvent 3 1 1 := by
  change (∑ i : Fin 3, if (1 : ℝ) < (![0, 1, 2] : Fin 3 → ℝ) i then 1 else 0 : ℕ) = 1
  rw [Fin.sum_univ_three]
  norm_num

example : countEvent 0 3 1 = ∅ := by ext x; simp [countEvent]

example : testError baseLaw alteredLaw (∅ : Set ℝ) = 1 / 2 := by simp [testError]

/-- A nondegenerate instance: two distinct laws meeting the assumptions of the same window. -/
theorem exists_distinct_window_laws : ∃ (v : Window) (P Q : Measure ℝ)
    (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
    IsPairTimeLaw (v.history v.a) P ∧ IsPairTimeLaw (v.history v.b) Q ∧ P ≠ Q :=
  ⟨w, baseLaw, alteredLaw, inferInstance, inferInstance, base_isPairTimeLaw,
    altered_isPairTimeLaw, distinct_laws⟩

end

end DomainsTest.Biology.PopulationGenetics.Coalescent.AncientSizeChange
