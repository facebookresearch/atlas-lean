/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Module.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import MathlibExt.Probability.HistoryMatchingNullspace

/-! # Reconstruction from two well readings -/

open MeasureTheory WantedExt.Probability.HistoryMatchingNullspace
open scoped Matrix

private abbrev cell (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
private abbrev wells : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![cell 0 + cell 1, cell 1 + cell 2]
private abbrev inventory := cell 0 + cell 1 + cell 2
private abbrev contrast := cell 0 - cell 2

private theorem wells_apply (x : Fin 3 → ℝ) : wells x = ![x 0 + x 1, x 1 + x 2] := by
  funext i
  fin_cases i <;> rfl

-- A decoder exists for the contrast, but not for the inventory even on the positive orthant.
-- A deterministic offset is also an admissible common noise law.
example (e : Fin 2 → ℝ) :
    (∃ f : (Fin 2 → ℝ) → ℝ, ∀ x, f (wells x) = contrast x) ∧
    (¬ ∃ f : (Fin 2 → ℝ) → ℝ, ∀ x, (∀ i, 0 < x i) → f (wells x) = inventory x) ∧
    (Measure.dirac e).map (fun z => wells ![1, 1, 1] + z) =
      (Measure.dirac e).map (fun z => wells ![3/2, 1/2, 3/2] + z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨x, y, hx, hy, hxy, hne⟩, _, hcontrast, _, hlaw⟩ :=
    historyMatchingNullspaceAmbiguity wells inventory contrast wells_apply
      (fun _ => rfl) (fun _ => rfl)
  refine ⟨⟨fun z => z 0 - z 1, fun v => (hcontrast v).symm⟩, ?_, hlaw (Measure.dirac e)⟩
  rintro ⟨f, hf⟩
  exact hne ((hf x hx).symm.trans ((congrArg f hxy).trans (hf y hy)))
