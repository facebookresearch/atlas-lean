/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.SphericalMassDistribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Tests for the field and circular speed of a hollow spherical shell -/

open MeasureTheory Real Set WantedExt.Physics

local notation "V" => EuclideanSpace ℝ (Fin 3)

-- A shell of unit density between radii one and two.
private noncomputable def shell : ℝ → ℝ := (Ioc 1 2).indicator (fun _ => 1)

-- The discontinuities at the two shell boundaries are allowed.
private lemma shell_hypotheses :
    Measurable (fun s : Ici (0 : ℝ) => shell s) ∧ (∀ s ∈ Ici (0 : ℝ), 0 ≤ shell s) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → BddAbove (shell '' Icc a b)) ∧
    IntegrableOn (fun s => shell s * min (s ^ 2) 1) (Ici (0 : ℝ)) := by
  refine ⟨(measurable_const.indicator measurableSet_Ioc).comp measurable_subtype_coe,
    fun s _ => indicator_nonneg (fun _ _ => zero_le_one) s, ?_, ?_⟩
  · intro a b _ _
    refine ⟨1, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    by_cases hs : s ∈ Ioc (1 : ℝ) 2 <;> simp [shell, hs]
  · have he (s : ℝ) : shell s * min (s ^ 2) 1 = shell s := by
      by_cases hs : s ∈ Ioc (1 : ℝ) 2
      · have h : 1 ≤ s ^ 2 := by nlinarith [hs.1, sq_nonneg (s - 1)]
        simp [min_eq_right h]
      · simp [shell, hs]
    simp_rw [he]
    exact ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by simp [Real.volume_Ioc]))).integrableOn

-- The density is nonzero, but at the inner boundary the field vanishes.
example {x : V} (hx : ‖x‖ = 1) :
    (-1 : ℝ) • (∫ y : V, (shell ‖y‖ / ‖x - y‖ ^ 3) • (x - y)) = 0 := by
  obtain ⟨hm, hn, hb, hi⟩ := shell_hypotheses
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have h := ((sphericalMassDistribution_field_circularVelocity zero_lt_one shell hm hn hb hi).2
    x hx').2.1
  have hz : (∫ s in (0 : ℝ)..1, shell s * s ^ 2) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    simp [shell, indicator_of_notMem (fun h : s ∈ Ioc (1 : ℝ) 2 => h.1.not_ge hs.2)]
  simpa only [hx, hz, mul_zero, one_mul, zero_div, neg_zero, zero_smul] using h

-- At the outer boundary the full mass is enclosed: for G = 1, v² = (4π · 7/3) / 2.
example {x : V} (hx : ‖x‖ = 2) :
    (√(2 * ‖(-1 : ℝ) • (∫ y : V, (shell ‖y‖ / ‖x - y‖ ^ 3) • (x - y))‖)) ^ 2 =
      14 * π / 3 := by
  obtain ⟨hm, hn, hb, hi⟩ := shell_hypotheses
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have h := (((sphericalMassDistribution_field_circularVelocity zero_lt_one shell hm hn hb hi).2
    x hx').2.2.2.2.2 2 hx).2
  have he (s : ℝ) : shell s * s ^ 2 = (Ioc 1 2).indicator (fun u : ℝ => u ^ 2) s := by
    by_cases hs : s ∈ Ioc (1 : ℝ) 2 <;> simp [shell, hs]
  have hmass : (∫ s in (0 : ℝ)..2, shell s * s ^ 2) = 7 / 3 := by
    simp_rw [he]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
        (show Ioc (1 : ℝ) 2 ⊆ Ioc 0 2 from fun s hs => ⟨zero_lt_one.trans hs.1, hs.2⟩),
      ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num
  rw [h]
  simp only [one_mul, hmass]
  ring
