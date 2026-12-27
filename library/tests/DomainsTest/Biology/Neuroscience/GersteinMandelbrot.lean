/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.GersteinMandelbrot

/-! # Endpoint and drift checks for the interspike interval -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open WantedExt.Biology.Neuroscience.GersteinMandelbrotWanted

-- A path that moves strictly away from the threshold never fires.
example : firstPassageTime 1 (-1) (fun _ (_ : Unit) ↦ 0) () = ⊤ := by
  apply hittingAfter_eq_top_iff.mpr
  intro t _
  change ¬ (1 : ℝ) ≤ -1 * t + √2 * 0
  linarith [t.coe_nonneg]

-- At unit time the two opposite drifts differ by the predicted factor.
example : isiDensity 1 (-1) 1 = exp (-1) * isiDensity 1 1 1 := by
  norm_num [isiDensity, exp_zero]
  ring

-- The driftless law on a nondegenerate interval has the Lévy exponent `-1 / (4t)`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    P {ω | firstPassageTime 1 0 B ω ∈ Set.Icc ((1 : ℝ≥0) : WithTop ℝ≥0) (2 : ℝ≥0)} =
      ENNReal.ofReal (∫ t in (1 : ℝ)..2,
        1 / √(4 * π) * t ^ (-(3 / 2 : ℝ)) * exp (-1 / (4 * t))) := by
  simpa [isiDensity] using
    measure_firstPassageTime_mem_Icc P B hB 1 0 zero_lt_one 1 2 zero_lt_one (by norm_num)

-- Including both endpoints does not give a point mass, even for negative drift.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | firstPassageTime 1 (-1) B ω = t} = 0 := by
  have hset : {ω | firstPassageTime 1 (-1) B ω = t} =
      {ω | firstPassageTime 1 (-1) B ω ∈ Set.Icc (t : WithTop ℝ≥0) t} := by
    ext ω
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
  rw [hset, measure_firstPassageTime_mem_Icc P B hB 1 (-1) zero_lt_one t t ht le_rfl]
  simp
