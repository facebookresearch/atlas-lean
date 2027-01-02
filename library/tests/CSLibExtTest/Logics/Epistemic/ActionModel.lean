/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.ActionModel
import CSLibExt.Logics.Epistemic.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for finite action models -/

namespace Cslib.Epistemic.ActionModelTests

-- Agent `0` has one directed arrow and agent `1` has no arrows.
private def asymmetric : ActionModel (Fin 2) (Formula Unit (Fin 2)) where
  Event := Bool
  finite_event := inferInstance
  nonempty_event := inferInstance
  rel a e e' := a = 0 ∧ e = false ∧ e' = true
  pre e := if e then .atom () else .bot

example : asymmetric.rel 0 false true := ⟨rfl, rfl, rfl⟩

example : ¬ asymmetric.rel 0 true false := by
  intro h
  exact Bool.noConfusion h.2.1

example : ¬ asymmetric.rel 1 false true := by
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) h.1

example : ¬ (∀ e, asymmetric.rel 0 e e) := by
  intro h
  exact Bool.noConfusion (h false).2.2

example : asymmetric.pre false = .bot := rfl
example : asymmetric.pre true = .atom () := rfl

-- Either event can be designated without altering the underlying action model.
private def falsePoint : PointedActionModel (Fin 2) (Formula Unit (Fin 2)) := ⟨asymmetric, false⟩
private def truePoint : PointedActionModel (Fin 2) (Formula Unit (Fin 2)) := ⟨asymmetric, true⟩

example : falsePoint.model = truePoint.model := rfl
example : falsePoint.model.pre falsePoint.event = .bot := rfl
example : truePoint.model.pre truePoint.event = .atom () := rfl

example {Agent L : Type*} [Finite Agent] [Nonempty Agent] (A : ActionModel Agent L)
    (h : IsEmpty A.Event) : False := by
  obtain ⟨e⟩ := A.nonempty_event
  exact h.false e

end Cslib.Epistemic.ActionModelTests
