/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.Quasireversible

/-! # Tests for quasireversibility -/

open MeasureTheory Set ProbabilityTheory ProbabilityTheory.Queueing

variable {Ω S C : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] {P : Measure Ω}

-- An idle queue can have a random initial state which never changes.
example [IsProbabilityMeasure P] [Countable C] {Y : Ω → S} (hY : Measurable Y) :
    IsQuasireversibleQueue (fun _ ↦ Y) (fun _ : C ↦ fun _ ↦ 0) (fun _ _ ↦ 0) P := by
  refine ⟨inferInstance, inferInstance, ?_, fun _ ↦ hY, fun _ ↦ rfl, ?_, ?_⟩
  · intro c
    constructor <;> exact ⟨measurable_const, Filter.Eventually.of_forall fun _ _ _ ↦ ⟨0, by simp⟩⟩
  · intro t u _ B _
    have heq : (⨆ _s ≤ t, mS.comap Y) = mS.comap Y := by
      exact le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl)
        (le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl))
    rw [heq]
  · exact fun _ ↦ ⟨indepFun_const_right Y _, indepFun_const_right Y _⟩

-- Read both open half-lines as vectors over all classes, not just one class at a time.
example {X : ℝ → Ω → S} {A D : C → Ω → Measure ℝ} (h : IsQuasireversibleQueue X A D P)
    (t : ℝ) :
    IndepFun (X t) (fun ω c ↦ (A c ω).restrict (Ioi t)) P ∧
      IndepFun (X t) (fun ω c ↦ (D c ω).restrict (Iio t)) P :=
  h.2.2.2.2.2.2 t
