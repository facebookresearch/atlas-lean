/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.VerificationCommandWeakestPreconditions

/-! # Tests for weakest preconditions of verification commands -/

namespace CSLibExtTest.ComputerScience.VerificationCommandWeakestPreconditions

open FirstOrder FirstOrder.Language Cslib.ProgramLogic.VerificationCommands

attribute [local instance] Language.emptyStructure

-- The equations compose: an assumption followed by an assertion of the same formula.
example (B Q : Language.empty.Formula (Fin 2)) :
    wp (.seq (.assume B) (.assert B)) Q = BoundedFormula.imp B (B ⊓ Q) := by
  rw [wp_seq, wp_assert, wp_assume]

-- A choice takes the conjunction of both branches.
example (B Q : Language.empty.Formula (Fin 2)) :
    wp (.choice (.assert B) (.assume B)) Q = (B ⊓ Q) ⊓ BoundedFormula.imp B Q := by
  rw [wp_choice, wp_assert, wp_assume]

-- The equation `x = y` of the two variables of the examples.
private def xEqY : Language.empty.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)

private theorem realize_xEqY (s : Store (Fin 2)) : xEqY.Realize s ↔ s 0 = s 1 := by
  simp [xEqY]

-- Substitution does not capture: after `x := y; havoc y`, the variable `x` keeps the old value of
-- `y` while `havoc y` can choose another integer, so the weakest precondition of `x = y` is false.
example (s : Store (Fin 2)) :
    ¬ (wp (.seq (.assign 0 (Term.var 1)) (.havoc 1)) xEqY).Realize s := by
  rw [wp_seq, wp_assign]
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst]
  change ¬ (wp (.havoc 1) xEqY).Realize _
  rw [realize_wp_havoc]
  intro h
  have h1 := (realize_xEqY _).1 (h (s 1 + 1))
  simp at h1

-- An assumption discards the paths on which it fails, whereas an assertion fails on them.
example (s : Store (Fin 2)) :
    (wp (.seq (.havoc 0) (.seq (.assume xEqY) (.assert xEqY))) ⊤).Realize s := by
  rw [wp_seq, realize_wp_havoc]
  intro n
  rw [wp_seq, wp_assume, wp_assert]
  simp

example (s : Store (Fin 2)) : ¬ (wp (.seq (.havoc 0) (.assert xEqY)) ⊤).Realize s := by
  rw [wp_seq, realize_wp_havoc]
  intro h
  have h1 := h (s 1 + 1)
  rw [wp_assert] at h1
  simp only [Formula.realize_inf, Formula.realize_top, and_true, realize_xEqY] at h1
  simp at h1

-- The weakest precondition of `assume ⊥` holds everywhere, and that of `assert ⊥` nowhere.
example (Q : Language.empty.Formula (Fin 2)) (s : Store (Fin 2)) :
    (wp (.assume ⊥) Q).Realize s :=
  realize_wp_assume_bot Q s

example (Q : Language.empty.Formula (Fin 2)) (s : Store (Fin 2)) :
    ¬ (wp (.assert ⊥) Q).Realize s :=
  not_realize_wp_assert_bot Q s

end CSLibExtTest.ComputerScience.VerificationCommandWeakestPreconditions
