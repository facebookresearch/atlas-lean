/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.TLAActions

/-! # Tests for TLA actions in the language of equality -/

namespace Cslib.LTS.TLA.Tests

open FirstOrder FirstOrder.Language

attribute [local instance] Language.emptyStructure

private def s : State ℕ ℕ := fun i => i
private def t : State ℕ ℕ := fun i => i + 1
private def r : Unit → ℕ := fun _ => 4

private def x : Language.empty.Term (ℕ ⊕ Unit) := .var (.inl 3)
private def P : Language.empty.Formula (ℕ ⊕ Unit) := x.equal (.var (.inr ()))

-- Priming selects the second state for the flexible name.
example : evalTerm (x.relabel (Sum.map Sum.inl id)) r s t = 3 := by
  rw [evalTerm_unprimed]
  rfl

example : evalTerm (x.relabel (Sum.map Sum.inr id)) r s t = 4 := by
  rw [evalTerm_primed]
  rfl

-- The rigid parameter stays 4 in both comparisons.
example : ¬Action (P.relabel (Sum.map Sum.inl id)) r s t := by
  rw [action_unprimed, P, Formula.realize_equal]
  exact show (3 : ℕ) ≠ 4 by decide

example : Action (P.relabel (Sum.map Sum.inr id)) r s t := by
  rw [action_primed, P, Formula.realize_equal]
  rfl

-- One action can compare values from both states.
private def step : Language.empty.Formula ((ℕ ⊕ ℕ) ⊕ Unit) :=
  (Term.var (.inl (.inl 4))).equal (.var (.inl (.inr 3)))

example : (LTS.mk fun a B b => Action B r a b).ActionClassEnabled {step} s := by
  rw [actionClassEnabled_singleton_iff]
  exact ⟨t, Formula.realize_equal.mpr rfl⟩

-- The new rigid value must equal the primed flexible value, which is 4.
private def body : Language.empty.Formula ((ℕ ⊕ ℕ) ⊕ (Unit ⊕ Unit)) :=
  (Term.var (.inr (.inr ()))).equal (.var (.inl (.inr 3)))

example : Action ((body.relabel (Equiv.sumAssoc _ _ _).symm).iExs Unit) r s t := by
  rw [action_iExs]
  exact ⟨fun _ => 4, Formula.realize_equal.mpr rfl⟩

example : ¬Action ((body.relabel (Equiv.sumAssoc _ _ _).symm).iAlls Unit) r s t := by
  rw [action_iAlls]
  intro h
  exact (show (3 : ℕ) ≠ 4 by decide) (Formula.realize_equal.mp (h fun _ => 3))

end Cslib.LTS.TLA.Tests
