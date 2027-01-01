/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.Psychometric
import Mathlib.Tactic.Linarith

/-!
# Uniform-noise discrimination with a linear transducer
-/

open Domains.Biology.Neuroscience.Psychometric MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

-- The unit-width uniform law has flat tails. Its three-quarter threshold is one quarter.
example :
    let ρ := (Icc (-(1 / 2) : ℝ) (1 / 2)).indicator (1 : ℝ → ℝ≥0∞)
    let μ := volume.withDensity ρ
    μ.real {w | 0 < (0 : ℝ) + w} = 1 / 2 ∧
    μ.real {w | 0 < 1 / 4 + w} = 3 / 4 ∧
    Tendsto (fun t : ℝ => cdf μ (1 / 4 * ((2 * t) / t))) (𝓝[>] 0) (𝓝 (cdf μ (1 / 2))) := by
  intro ρ μ
  have hm : Measurable ρ := measurable_one.indicator measurableSet_Icc
  have he : Function.Even ρ := by
    intro w
    have h : -w ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ↔ w ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [ρ, indicator, h, Pi.one_apply]
  have hμ : μ = volume.restrict (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    withDensity_indicator_one measurableSet_Icc
  let _ : IsProbabilityMeasure (volume.withDensity ρ) := by
    change IsProbabilityMeasure μ
    rw [hμ]
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have h := threshold_normalization ρ hm he id strictMono_id 0
  have hp : μ.real {w | 0 < (0 + 1 / 4 - 0) + w} = 3 / 4 := by
    refine (h.1 (1 / 4)).trans ?_
    change cdf μ (0 + 1 / 4 - 0) = 3 / 4
    rw [cdf_eq_real, measureReal_def, hμ, Measure.restrict_apply measurableSet_Iic]
    have hi : Iic (0 + 1 / 4 - 0 : ℝ) ∩ Icc (-(1 / 2)) (1 / 2) = Icc (-(1 / 2)) (1 / 4) := by
      ext w
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨ha, hb, _⟩
        exact ⟨hb, by linarith⟩
      · rintro ⟨ha, hb⟩
        exact ⟨by linarith, ha, by linarith⟩
    rw [hi, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨by simpa [μ] using h.2.1, by simpa using hp, ?_⟩
  have ht := h.2.2.2.1 (1 / 4) (3 / 4) (by norm_num) (by constructor <;> norm_num) hp
  have hl := (ht.2.2 1 (hasDerivAt_id 0) one_pos).1 2 (by norm_num)
  norm_num [μ] at hl ⊢
  exact hl.2
