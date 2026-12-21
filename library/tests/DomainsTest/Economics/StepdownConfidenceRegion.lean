/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.StepdownConfidenceRegion

/-!
# Tests for step-down inference
-/

open MeasureTheory Domains.Economics.PartialIdentification
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)

-- Tied minimisers are all true nulls. Omitting just one always causes a familywise error.
example : familywiseErrorRate P (identifiedSet (fun (_ : Bool) _ => 0) P)
    (fun _ => {false}) = 1 := by
  have h : identifiedSet (fun (_ : Bool) _ => 0) P = Set.univ := by
    ext θ
    simp [identifiedSet, isMinOn_iff]
  simp [h, familywiseErrorRate]

-- A cutoff can fall from a singleton to the full space and still be monotone at the empty set.
example : IsMonotoneCriticalValue (∅ : Set Bool) (fun K => if K = {false} then 1 else 0) := by
  intro K _
  simp only [Set.empty_ne_singleton, ite_false]
  split <;> simp

-- The first cutoff retains the tie at zero. The next cutoff rises, but the procedure stops
-- with the current singleton, not the larger sublevel set of that new cutoff.
example : stepdownConfidenceRegion (fun b : Bool => if b then 1 else 0)
    (fun S => if true ∈ S then 0 else 1) = Part.some {false} := by
  unfold stepdownConfidenceRegion
  rw [PFun.fix_fwd_eq (a' := {false}) (by
    simp [stepdownStep, Bool.forall_bool, not_le.mpr zero_lt_one]
    ext b
    cases b <;> simp [not_le.mpr zero_lt_one])]
  apply Part.eq_some_iff.mpr
  apply PFun.fix_stop
  simp [stepdownStep]

-- With no statistic below or at the cutoff, the empty set is returned, not divergence.
example : stepdownConfidenceRegion (fun _ : ℕ => 0) (fun _ => -1) = Part.some ∅ := by
  unfold stepdownConfidenceRegion
  rw [PFun.fix_fwd_eq (a' := ∅) (by simp [stepdownStep, not_le.mpr zero_lt_one])]
  apply Part.eq_some_iff.mpr
  apply PFun.fix_stop
  simp [stepdownStep]
