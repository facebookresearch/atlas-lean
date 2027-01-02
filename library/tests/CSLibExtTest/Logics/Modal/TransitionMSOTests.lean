/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.TransitionMSO
import Mathlib.Data.Fin.VecNotation

/-! # Transition MSO with overlapping proposition valuations and infinite sets -/

namespace Cslib.Logic.GraphMSO.Tests

open Cslib.Modal.StepwiseRemoval (RelModel)
open Formula

private def steps : RelModel ℕ Bool Bool where
  nonempty_world := inferInstance
  rel a s t := if a then t = s + 1 else t = s + 2
  valuation s _ := s = 0

-- Both propositions hold at state zero.
example : (((lab true 0).imp ((lab false 0).imp .bot)).imp .bot :
    Formula Bool Bool 1 0).RealizeTransition steps ![0] Fin.elim0 := by
  rw [realizeTransition_and]
  simp [RealizeTransition, steps]

-- Neither proposition holds at state one.
example : ¬ (((lab true 0).imp .bot).imp (lab false 0) :
    Formula Bool Bool 1 0).RealizeTransition steps ![1] Fin.elim0 := by
  rw [realizeTransition_or]
  simp [RealizeTransition, steps]

example : ¬ (eq 0 1 : Formula Bool Bool 2 0).RealizeTransition steps ![2, 3] Fin.elim0 := by
  simp [RealizeTransition]

example : (edge true 0 1 : Formula Bool Bool 2 0).RealizeTransition steps ![2, 3] Fin.elim0 := by
  simp [RealizeTransition, steps]

example : ¬ (edge false 0 1 : Formula Bool Bool 2 0).RealizeTransition steps ![2, 3] Fin.elim0 := by
  simp [RealizeTransition, steps]

-- A successor of the free state exists. The binder shifts that state to index one.
example : ((all ((edge true 1 0).imp .bot)).imp .bot : Formula Bool Bool 1 0).RealizeTransition
    steps ![4] Fin.elim0 := by
  rw [realizeTransition_ex]
  exact ⟨5, by simp [RealizeTransition, steps]⟩

-- An infinite set is required to contain every natural number.
example : ((allSet ((all (mem 0 0)).imp .bot)).imp .bot : Formula Bool Bool 0 0).RealizeTransition
    steps Fin.elim0 Fin.elim0 := by
  rw [realizeTransition_exSet]
  exact ⟨Set.univ, by simp [RealizeTransition]⟩

-- A set binder shifts only the set variables.
example : (allSet ((mem 0 0).imp (mem 0 1)) : Formula Bool Bool 1 1).RealizeTransition
    steps ![4] ![{4}] := by
  simp [RealizeTransition]

private def graph : LabelledGraph Bool Bool Unit where
  label := id
  edge x _ y := x ≠ y

example : (all (eq 0 0) : Formula Bool Unit 0 0).RealizeTransition
    ⟨inferInstance, fun a s t => graph.edge s a t, fun s p => graph.label s = p⟩
    Fin.elim0 Fin.elim0 := by
  rw [realizeTransition_iff_realize graph]
  simp

end Cslib.Logic.GraphMSO.Tests
