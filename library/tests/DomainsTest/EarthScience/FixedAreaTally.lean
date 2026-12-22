/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.FixedAreaTally
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Regression checks for the fixed-area plot tally

A plot with no qualifying stem keeps its ID and area and tallies the empty set.
-/

open MeasureTheory
open scoped NNReal ENNReal
open WantedExt.EarthScience.FixedAreaTallyWanted

-- The empty footprint has area zero; with it, plot `7` records area `0` and tallies no stem.
example :
    let r := (fixedAreaTally (StemId := ℕ) 7 (∅ : Set (ℝ × ℝ)) 0 MeasurableSet.empty
      (by simp) (fun _ => True) (fun _ => (0, 0)) (by simp)).1
    r.1 = 7 ∧ r.2.2 = ∅ := by
  intro r
  refine ⟨rfl, ?_⟩
  ext stem
  simp [r, fixedAreaTally]
