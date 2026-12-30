/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MolecularEvolution.ParallelSelectionRounds
import Mathlib.Tactic.NormNum

open ProbabilityTheory MolecularEvolution MeasureTheory

example : (∫ w : Fin 1 → ℕ, (geometricCompletionTime w : ℝ) ∂Measure.pi fun _ =>
    geometricMeasure (uniformMatchChance (2 ^ 3) (by decide))) = 8 := by
  convert (parallelSelection_vs_blindSearch (K := 2) (L := 3) (by decide) (by decide)).2 using 1
  norm_num
