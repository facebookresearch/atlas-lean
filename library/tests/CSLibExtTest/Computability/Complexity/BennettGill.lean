/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BennettGill
import Mathlib.Tactic.NormNum

open Cslib.Complexity.Classes Cslib.BennettGillWanted MeasureTheory ProbabilityTheory

private noncomputable abbrev fair := bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩
private noncomputable abbrev oracles := Measure.infinitePi (fun _ : List Bool => fair)

-- The exceptional event is equality, not failure of an unrelativized inclusion.
example : oracles {A | PWithOracle A = NPWithOracle A} = 0 := by
  simpa only [not_not] using ae_iff.mp bennett_gill

-- Either value at a prescribed query is compatible with separation.
example (u : List Bool) (b : Bool) :
    ∃ A : List Bool → Bool, A u = b ∧ PWithOracle A ≠ NPWithOracle A := by
  by_contra! h
  have hz : oracles {A | A u = b} = 0 := measure_mono_null
    (fun A ha => not_not_intro (h A ha)) (ae_iff.mp bennett_gill)
  have hm := (measurePreserving_eval_infinitePi (fun _ : List Bool => fair) u).measure_preimage
    (measurableSet_singleton b).nullMeasurableSet
  change oracles {A | A u = b} = fair {b} at hm
  have hr : fair.real {b} = 0 := by simp [Measure.real, ← hm, hz]
  rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)] at hr
  cases b <;> norm_num at hr
