/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.MeasurableLeftLimit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

open Filter
open scoped Topology NNReal

-- At the minimal time the pre-jump observation is the observation at time zero.
example {Ω : Type*} (X : ℝ≥0 → Ω → ℕ) (ω : Ω) :
    Function.leftLim (fun s ↦ X s ω) 0 = X 0 ω :=
  leftLim_eq_of_isBot (fun x ↦ show (0 : ℝ≥0) ≤ x from zero_le)

-- A jump at the observation time: the pre-jump value is the random variable `Y`, not zero.
example {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℕ) (hY : Measurable Y) :
    Measurable (fun ω ↦ Function.leftLim (fun s : ℝ ↦ if s < 1 then Y ω else 0) 1) := by
  apply measurable_leftLim_of_measurable_until (X := fun s ω ↦ if s < (1 : ℝ) then Y ω else 0)
  · intro s _
    by_cases hs : s < 1 <;> simp only [hs, ↓reduceIte]
    · exact hY
    · exact measurable_const
  · intro ω
    refine ⟨Y ω, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [ite_eq_left (show s < 1 from hs)]
