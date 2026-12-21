/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FlatRotationCurve
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Tests for flat rotation curves with a cutoff or a missing radius -/

open Domains.Physics Filter MeasureTheory Real Set

namespace FlatRotationCurveTest

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def profile (S : Set ℝ) : ℝ → ℝ := S.indicator (fun r => 1 / r ^ 2)

-- The mass integrand is constant near zero before truncation; the tail weight leaves 1/r².
private lemma profile_hypotheses {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun s : Ici (0 : ℝ) => profile S s) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ profile S s) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (profile S '' Icc a b)) ∧
    IntegrableOn (fun s => profile S s * min (s ^ 2) 1) (Ici (0 : ℝ)) := by
  have hm : Measurable (fun s : ℝ => 1 / s ^ 2) := by fun_prop
  refine ⟨(hm.indicator hS).comp measurable_subtype_coe,
    fun s _ => indicator_nonneg (fun _ _ => by positivity) s, ?_, ?_⟩
  · intro a b ha _
    refine ⟨1 / a ^ 2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    by_cases h : r ∈ S
    · rw [profile, indicator_of_mem h]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hr.1 2)
    · rw [profile, indicator_of_notMem h]
      positivity
  · have hi : IntegrableOn (fun s : ℝ => 1 / s ^ 2 * min (s ^ 2) 1) (Ici 0) := by
      rw [← Icc_union_Ioi_eq_Ici (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
      constructor
      · refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne 0)]
          with s hs hne
        rw [min_eq_left (pow_le_one₀ hs.1 hs.2), div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
      · refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
          (fun s hs => ?_) measurableSet_Ioi
        have hs₁ : 1 < s := hs
        simp [min_eq_right (one_le_pow₀ hs₁.le), rpow_neg (zero_le_one.trans hs₁.le)]
    exact (hi.indicator hS).congr_fun (fun _ _ => indicator_mul_left _ _ _) measurableSet_Ici

-- Cutting off the density at one leaves the circular speed unchanged strictly inside.
private lemma finite_cutoff (r : ℝ) (hr : r ∈ Ioo 0 1) :
    let ρ := profile (Ioo 0 1)
    let g (x : V) := (-1 : ℝ) • ∫ y : V, (ρ ‖y‖ / ‖x - y‖ ^ 3) • (x - y)
    √(r * ‖g (EuclideanSpace.single 0 r)‖) = √(4 * π) := by
  obtain ⟨hm, hn, hb, hi⟩ := profile_hypotheses (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have h := flatRotationCurve zero_lt_one (show 0 < √(4 * π) by positivity)
    ((1 : ℝ) : WithTop ℝ) (WithTop.coe_pos.mpr zero_lt_one) _ hm hn hb hi
  refine (h.1.trans h.2.1).mpr ?_ r ⟨hr.1, WithTop.coe_lt_coe.mpr hr.2⟩
  simp only [WithTop.coe_lt_coe]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with s hs
  rw [profile, indicator_of_mem hs, sq_sqrt (by positivity), mul_one]
  field_simp

-- Altering a single positive radius does not affect the conclusion about total mass.
private lemma infinite_mass :
    let ρ := profile {1}ᶜ
    ρ 1 = 0 ∧ Tendsto (fun r => 4 * π * ∫ s in (0 : ℝ)..r, ρ s * s ^ 2) atTop atTop := by
  obtain ⟨hm, hn, hb, hi⟩ := profile_hypotheses (measurableSet_singleton (1 : ℝ)).compl
  have h := flatRotationCurve zero_lt_one (show 0 < √(4 * π) by positivity)
    ⊤ (WithTop.coe_lt_top 0) _ hm hn hb hi
  refine ⟨by simp [profile], (h.2.2.2 rfl ?_).2⟩
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 : ℝ))] with s hs
  rw [profile, indicator_of_mem (show s ∈ ({1} : Set ℝ)ᶜ from hs), sq_sqrt (by positivity), mul_one]
  field_simp

end FlatRotationCurveTest
