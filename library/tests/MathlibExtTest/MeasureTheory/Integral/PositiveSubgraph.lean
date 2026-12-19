/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.PositiveSubgraph

open Set MeasureTheory
open scoped ENNReal

-- Zero height excludes all positive coordinates, including coordinates arbitrarily close to zero.
example {X : Type*} : positiveSubgraph (fun _ : X ↦ (0 : ℝ≥0∞)) = ∅ := by
  ext z
  simp [positiveSubgraph]

-- Infinite height includes every positive real height, not just a truncated interval.
example {X : Type*} : positiveSubgraph (fun _ : X ↦ (∞ : ℝ≥0∞)) = univ := by
  ext z
  simp [positiveSubgraph]

-- Equality with the graph itself is excluded at finite height.
example (x : ℕ) : (x, (⟨1, by norm_num⟩ : Ioi (0 : ℝ))) ∉
    positiveSubgraph (fun _ : ℕ ↦ (1 : ℝ≥0∞)) := by
  simp [positiveSubgraph]
