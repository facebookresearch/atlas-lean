/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.PoissonRestart
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic.NormNum

/-! # A completely unsuccessful initial state followed by successful restart trials -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

local notation "T₊" => Ioi (0 : ℝ≥0∞)
local notation "R₊" => Ioi (0 : ℝ≥0)
local notation "Trial" => T₊ × R₊

private noncomputable abbrev finish : T₊ := ⟨ENNReal.ofReal (log 2),
  ENNReal.ofReal_pos.mpr (log_pos (by norm_num))⟩
private noncomputable abbrev never : T₊ := ⟨⊤, by simp⟩

-- Realize a rate-one exponential clock on strictly positive finite deadlines.
private lemma exists_clock : ∃ ν : ProbabilityMeasure R₊,
    HasLaw (fun d : R₊ ↦ (d.val : ℝ)) (expMeasure 1) ν.toMeasure := by
  let E := expMeasure 1
  have : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos
  let f := fun d : R₊ ↦ (d.val : ℝ)
  have hcoe : MeasurableEmbedding (fun d : ℝ≥0 ↦ (d : ℝ)) := by
    apply NNReal.isEmbedding_coe.measurableEmbedding
    have hrange : range (fun d : ℝ≥0 ↦ (d : ℝ)) = Ici 0 := by
      ext x
      constructor
      · rintro ⟨d, rfl⟩
        exact NNReal.coe_nonneg d
      · intro hx
        exact ⟨x.toNNReal, coe_toNNReal x hx⟩
    rw [hrange]
    exact measurableSet_Ici
  have hpos : MeasurableEmbedding (Subtype.val : R₊ → ℝ≥0) :=
    MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ≥0)))
  have he : MeasurableEmbedding f := hcoe.comp hpos
  have hr : range f = Ioi 0 := by
    ext x; constructor
    · rintro ⟨d, rfl⟩; exact_mod_cast d.property
    · intro hx; exact ⟨⟨x.toNNReal, toNNReal_pos.mpr hx⟩, coe_toNNReal x (le_of_lt hx)⟩
  have h1 : E (Ioi 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top E _)]
    change ENNReal.ofReal ((expMeasure 1).real (Ioi 0)) = 1
    rw [expMeasure_real_Ioi_of_nonneg one_pos le_rfl]; simp
  have : IsProbabilityMeasure (E.comap f) := ⟨by rw [he.comap_apply, image_univ, hr, h1]⟩
  refine ⟨⟨E.comap f, this⟩, he.measurable.aemeasurable, ?_⟩
  change (E.comap f).map f = E
  rw [he.map_comap, hr]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]; change E (Ioi 0)ᶜ = 0
  rw [prob_compl_eq_one_sub measurableSet_Ioi, h1, tsub_self]

-- A reset-state trial lasts log 2 without resetting, so it beats the clock half the time.
-- Starting instead at a state that can never finish adds one full mean clock interval.
example : ∃ ν : ProbabilityMeasure R₊,
    let M := Measure.infinitePi (fun _ : ℕ ↦ (Measure.dirac finish).prod ν.toMeasure)
    HasLaw (fun d : R₊ ↦ (d.val : ℝ)) (expMeasure 1) ν.toMeasure ∧
    (∫⁻ ω, Restart.elapsed ω ∂M) = 1 ∧
    (∫⁻ z : Trial × (ℕ → Trial), min z.1.1.val (z.1.2.val : ℝ≥0∞) +
      (if z.1.1.val ≤ (z.1.2.val : ℝ≥0∞) then 0 else Restart.elapsed z.2)
      ∂((Measure.dirac never).prod ν.toMeasure).prod M) = 2 := by
  obtain ⟨ν, hν⟩ := exists_clock
  refine ⟨ν, hν, ?_⟩
  have h := Restart.poisson_restart_mean one_pos ν hν (Measure.dirac finish) (Measure.dirac never)
    (by
      rw [Measure.dirac_apply_of_mem (ENNReal.ofReal_lt_top : finish ∈ {u : T₊ | u.val < ⊤})]
      simp)
  obtain ⟨_, _, _, _, hsame, _, hdiff, _⟩ := h
  simp only [lintegral_dirac, finish, never, ENNReal.ofReal_ne_top, ite_false, ite_true,
    ENNReal.toReal_ofReal (log_pos (by norm_num : (1 : ℝ) < 2)).le, neg_one_mul, exp_neg,
    exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_one, tsub_zero, one_mul,
    ENNReal.one_sub_inv_two] at hsame hdiff
  exact ⟨hsame.trans (ENNReal.div_self (by norm_num) (by norm_num)), hdiff.trans (by simp)⟩
