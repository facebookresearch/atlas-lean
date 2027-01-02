/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.MarkedTimeRescaling

/-! # Tests for rescaling finite marked Poisson laws -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathlibExt.Probability.PoissonPointProcess
open scoped ENNReal

-- A constant density doubles elapsed time until the end of observation.
example : markedTime 3 (fun _ : ℝ × Unit ↦ 2) (1, ()) = (2, ()) := by
  have hi : Iic (1 : ℝ) ∩ Icc 0 3 = Icc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · exact fun h ↦ ⟨h.2, h.1, h.2.trans (by norm_num)⟩
  simp only [markedTime, measureReal_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hi, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

-- A mark of zero intensity has a singleton time section, not an empty one.
example (m : Bool) : (fun t : ℝ ↦ (t, m)) ⁻¹' markedRegion 2 (fun _ ↦ 0) = {0} := by
  ext t
  simp [markedRegion, markedTime]

-- The projection formula also applies at zero total mass.
example : ((poissonPointProcess (0 : Measure (ℝ × Unit))).map
    (fun η ↦ η.map (markedTime 1 (fun _ ↦ 0)))).map (fun η ↦ η.map Prod.fst) =
      poissonPointProcess (0 : Measure ℝ) := by
  have h : IsFiniteMeasure (((volume.restrict (Icc (0 : ℝ) 1)).prod (Measure.dirac ())).withDensity
      (fun _ ↦ 0)) := by simp; infer_instance
  obtain ⟨_, _, _, _, hproj, _⟩ :=
    poissonPointProcess_markedTime 1 (Measure.dirac ()) (f := fun _ ↦ 0) measurable_const
  have he := map_markedTime 1 (Measure.dirac ()) (f := fun _ ↦ 0) measurable_const
  simp at he
  simpa [← he] using hproj

-- Even at the spike time itself the right-hand rate sees no jump.
example : Tendsto (fun d : ℝ ↦ (Measure.dirac ()).real
    {ω : Unit | (1 : ℝ) ∈ Ioc 1 (1 + d) ∧ ω ∈ (univ : Set Unit)} / d)
    (𝓝[>] 0) (𝓝 0) :=
  fixedSpike_zero_rate.1 1 univ
