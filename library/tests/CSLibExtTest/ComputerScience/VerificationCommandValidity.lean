/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.VerificationCommandValidity

/-! # Tests for validity of verification conditions -/

namespace CSLibExtTest.ComputerScience.VerificationCommandValidity

open FirstOrder FirstOrder.Language Cslib.ProgramLogic.VerificationCommands

attribute [local instance] Language.emptyStructure

private abbrev E := executionSemantics Language.empty Bool

private def equalXY : Language.empty.Formula Bool := (Term.var false).equal (Term.var true)

-- The condition guarantees the postcondition on an actual successful execution.
example (s t : Store Bool) (ht : E.exec (.assign false (Term.var true)) s (.ok t)) :
    t false = t true := by
  have hv : ∀ s : Store Bool, ((⊤ : Language.empty.Formula Bool).imp
      (wp (.assign false (Term.var true)) equalXY)).Realize s := by
    intro s
    rw [Formula.realize_imp, realize_wp_assign]
    intro _
    simp [equalXY]
  have hq := (safe_of_valid_wp E (.assign false (Term.var true)) ⊤ equalXY hv s
    (Formula.realize_top.mpr trivial)).2 t ht
  simpa [equalXY] using hq

-- No successful path is required when the initial assumption is false.
example : ∀ s : Store Bool, E.safe (.seq (.assume ⊥) (.seq (.assert ⊥) (.assert ⊥))) s := by
  apply (valid_wp_iff_safe_harness E (.assert ⊥) ⊥ ⊥).mp
  intro s
  simp

-- One successful branch does not excuse another branch failing.
example : ¬ ∀ s : Store Bool, E.safe
    (.seq (.assume ⊤) (.seq (.choice (.assume ⊤) (.assert ⊥)) (.assert ⊤))) s := by
  intro h
  have hv := (valid_wp_iff_safe_harness E (.choice (.assume ⊤) (.assert ⊥)) ⊤ ⊤).mpr h
  simpa [wp_choice, wp_assume, wp_assert] using hv (fun _ => 0)

-- Failure may occur at the final assertion even when the body is safe.
example : ¬ ∀ s : Store Bool, E.safe (.seq (.assume ⊤) (.seq (.assume ⊤) (.assert ⊥))) s := by
  intro h
  have hv := (valid_wp_iff_safe_harness E (.assume ⊤) ⊤ ⊥).mpr h
  simpa [wp_assume] using hv (fun _ => 0)

end CSLibExtTest.ComputerScience.VerificationCommandValidity
