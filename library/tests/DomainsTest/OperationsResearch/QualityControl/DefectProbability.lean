/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.QualityControl.DefectProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Specification endpoints, off-center limits, and non-identification of defect rates -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open OperationsResearch.QualityControl

namespace DomainsTest.OperationsResearch.QualityControl.DefectProbability

private noncomputable abbrev P : Measure ℝ :=
  (1 / 32 : ℝ≥0) • Measure.dirac 6 + (15 / 16 : ℝ≥0) • Measure.dirac 10 +
    (1 / 32 : ℝ≥0) • Measure.dirac 14
private noncomputable abbrev Q : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac 9 + (1 / 2 : ℝ≥0) • Measure.dirac 11

-- Off center, it is the distance 10-7, not the half-width (16-7)/2, that enters the bound.
example : P.real {x | x < 7 ∨ 16 < x} ≤ 1 / 9 ∧ P.real {x | x < 7 ∨ 16 < x} = 1 / 32 := by
  have ⟨hP, hLp, hm, hv, _⟩ := processCapability_equal_indices_distinct_defects.1 P (Or.inl rfl)
  have hs : populationSD P id = 1 := by norm_num [populationSD, hv]
  have hb := processCapability_defect_bound hLp 7 16
  simp only [id_eq, hm, hs] at hb
  norm_num [processCapabilityIndices] at hb
  refine ⟨hb.2, ?_⟩
  norm_num [P, measureReal_add_apply, Measure.dirac_real_apply, indicator_apply]

-- Both extreme atoms lie exactly at the specification limits. They are not defects.
example : P.real {x | x < 6 ∨ 14 < x} = 0 ∧ P.real ({6, 14} : Set ℝ) = 1 / 16 := by
  constructor <;>
    norm_num [P, measureReal_add_apply, Measure.dirac_real_apply, indicator_apply]

-- Even fixing the limits, no function of the pair of indices yields every defect rate.
example : ¬ ∃ f : ℝ × ℝ → ℝ, ∀ (ν : Measure ℝ), IsProbabilityMeasure ν → MemLp id 2 ν →
    0 < populationSD ν id → f (processCapabilityIndices 7 13 (∫ x, x ∂ν) (populationSD ν id)) =
      ν.real {x | x < 7 ∨ 13 < x} := by
  rintro ⟨f, hf⟩
  obtain ⟨h, hp, hq⟩ := processCapability_equal_indices_distinct_defects
  have ⟨pi, pl, _, pvar, pc⟩ := h P (Or.inl rfl)
  have ⟨qi, ql, _, qvar, qc⟩ := h Q (Or.inr rfl)
  have h1 := hf P pi pl (by norm_num [populationSD, pvar])
  have h2 := hf Q qi ql (by norm_num [populationSD, qvar])
  rw [pc, hp] at h1; rw [qc, hq] at h2; linarith

end DomainsTest.OperationsResearch.QualityControl.DefectProbability
