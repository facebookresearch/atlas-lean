/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.PiCalculus.Late
import Mathlib.Order.Bounds.Basic

/-!
# Tests for late π-calculus transitions
-/

namespace Cslib.PiCalculus.Late

private abbrev arity (_ : Unit) := 1

private abbrev Proc := Agent ℕ arity

-- One equation: the sole identifier sends its parameter on itself.
private def eqns : Equations ℕ arity where
  params _ _ := 0
  body _ := .out 0 0 .nil
  distinct _ := fun _ _ _ => Subsingleton.elim _ _
  closed _ := by
    intro z hz
    simp [Agent.fn] at hz
    exact ⟨0, hz.symm⟩
  finite _ := by
    apply Set.finite_empty.subset
    intro z hz
    cases hz with | out h => cases h

example : Step eqns (.call () (fun _ => 7)) (.out 7 7) .nil := by
  apply Step.call
  have h : Substitution.actuals eqns () (fun _ => 7) 0 = 7 :=
    Substitution.actuals_param eqns () (fun _ => 7) 0
  change Step eqns ((Agent.out 0 0 .nil).subst _) _ _
  simp only [Agent.subst_out, Agent.subst_nil, h]
  exact .out

-- Renaming 1 to 0 cannot capture the free subject; 0 and 1 are both excluded.
example : (Agent.nu 0 (.out 1 0 .nil) : Proc).subst (.single 1 0) = .nu 2 (.out 0 2 .nil) := by
  have h : (Agent.out 1 0 .nil : Proc).binder (.out 0 0 .nil) 0 (.single 1 0) = 2 := by
    unfold Agent.binder
    apply (Substitution.fresh_spec ..).unique
    constructor
    · simp [Agent.fn, Substitution.single]
    · intro x hx
      simp [Agent.fn] at hx
      omega
  have hbody : (Agent.out 1 0 .nil : Proc).subst (.single 1 0) = .out 0 0 .nil := by
    simp [Substitution.single]
  rw [Agent.subst_nu, hbody, h]
  simp [Substitution.single]

-- Even with an empty continuation the first name moved by the substitution is skipped.
-- The subject is outside the scope of the input binder.
example : (Agent.inp 0 0 .nil : Proc).subst (.single 0 4) = .inp 4 1 .nil := by
  have h : (Agent.nil : Proc).binder .nil 0 (.single 0 4) = 1 := by
    unfold Agent.binder
    apply (Substitution.fresh_spec ..).unique
    constructor
    · simp [Agent.fn, Substitution.single]
    · intro x hx
      by_contra! hlt
      have : x = 0 := by omega
      simp [this, Substitution.single] at hx
  rw [Agent.subst_inp, Agent.subst_nil, h]
  simp [Substitution.single]

private theorem input : Step eqns (.inp 1 2 (.out 2 4 .nil)) (.inp 1 3) (.out 3 4 .nil) := by
  have h := Step.inp (e := eqns) (x := 1) (z := 2) (w := 3) (p := .out 2 4 .nil)
    (by simp [Agent.fn])
  simpa [Substitution.single] using h

-- Now the placeholder 3 becomes the transmitted value 8.
example : Step eqns (.par (.out 1 8 .nil) (.inp 1 2 (.out 2 4 .nil))) .tau
    (.par .nil (.out 8 4 .nil)) := by
  simpa [Substitution.single] using (Step.commL (y := 8) (p' := .nil) .out input)

-- A bound output instead closes the two derivatives under a common restriction.
example : Step eqns (.par (.inp 1 2 (.out 2 4 .nil)) (.nu 8 (.out 1 8 .nil))) .tau
    (.nu 3 (.par (.out 3 4 .nil) .nil)) := by
  apply Step.closeR input
  simpa using (Step.openOut (e := eqns) (x := 1) (y := 8) (w := 3) (p' := .nil)
    .out (by decide) (by simp [Agent.fn]))

-- No input label can bind the already free object 4 in this continuation.
example (q : Proc) : ¬ Step eqns (.inp 1 2 (.out 2 4 .nil)) (.inp 1 4) q := by
  intro h
  cases h with | inp hf => simp [Agent.fn] at hf

end Cslib.PiCalculus.Late
