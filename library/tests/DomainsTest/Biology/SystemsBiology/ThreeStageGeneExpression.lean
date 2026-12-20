/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.SystemsBiology.ThreeStageGeneExpression
import Mathlib.Tactic.NormNum

/-! # Boundary tests for three-stage gene expression -/

open ThreeStageGeneExpression MeasureTheory Set
open scoped ENNReal NNReal

namespace ThreeStageGeneExpressionTest

variable {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)

-- Either switching rate may vanish.
example : IsStationaryGene μ (fun _ _ ↦ false) 0 1 := by
  simp [IsStationaryGene]
  exact measurable_const

example : IsStationaryGene μ (fun _ _ ↦ true) 1 0 := by
  simp [IsStationaryGene]
  exact measurable_const

example (Y : ℝ → Ω → Bool) : ¬IsStationaryGene μ Y 0 0 := by
  simp [IsStationaryGene]

example (r₂ r₃ : ℝ≥0) (F₂ F₃ : Measure ℝ≥0) [IsProbabilityMeasure F₂]
    [IsProbabilityMeasure F₃] : IsProbabilityMeasure (expressionLaw μ r₂ r₃ F₂ F₃) := by
  unfold expressionLaw
  infer_instance

-- A deterministic lifetime distinguishes the strict tail and the sign of its argument.
example : normalizedTail (Measure.dirac 2) 2 = 0 ∧
    normalizedTail (Measure.dirac 2) (-2) = 1 / 2 := by
  norm_num [normalizedTail, measureReal_def, Measure.dirac_apply, indicator]

private noncomputable def oneBirth {α : Type*} [MeasurableSpace α] (x : α) : Births α :=
  fun n ↦ if n = -1 then Measure.dirac (-1, x) else 0

private lemma oneBirth_sum {α : Type*} [MeasurableSpace α] (x : α) :
    Measure.sum (oneBirth x) = Measure.dirac (-1, x) := by
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single (-1)]
  · simp [oneBirth]
  · intro n hn
    simp [oneBirth, hn]

-- The transcript expires exactly at zero, and the gene is on only at transcription.
example (N : Births ℝ≥0) :
    mrnaCount (fun t (_ : Unit) ↦ decide (t = -1)) ((), oneBirth (1, N)) = 1 := by
  simp only [mrnaCount, oneBirth_sum]
  exact Measure.dirac_apply_of_mem (by norm_num)

-- A transcript ending at -1 can still contribute a protein at zero. A later start or
-- an earlier end of the same transcript would exclude that translation.
example : proteinsFrom (-2) 1 (oneBirth 1) = 1 ∧
    proteinsFrom 0 1 (oneBirth 1) = 0 ∧ proteinsFrom (-3) 1 (oneBirth 1) = 0 ∧
    proteinsFrom (-2) 1 (oneBirth 0) = 0 := by
  norm_num [proteinsFrom, oneBirth_sum, Measure.dirac_apply, indicator]

example (ω : Ω × Transcriptions) :
    mrnaCount (fun _ _ ↦ false) ω = 0 ∧ proteinCount (fun _ _ ↦ false) ω = 0 := by
  simp [mrnaCount, proteinCount]

end ThreeStageGeneExpressionTest
