/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.WhileExecution

/-!
# Tests for executions of while programs over a structure

Equality of variables over the natural numbers suffices to test both branches, a guard
that changes after one iteration, and a loop that can never reach its exit rule.
-/

namespace Cslib.IMP.SyntacticVCG

open FirstOrder FirstOrder.Language

private instance testStructure : Language.empty.Structure ℕ := Language.emptyStructure

private abbrev copy : Cmd Language.empty ℕ := .assign 0 (.var 1)
private abbrev same : Language.empty.Formula ℕ := (Term.var 0).equal (.var 1)
private abbrev start : ℕ → ℕ := id
private abbrev afterCopy := Function.update start 0 1

example : copy.vars = {0, 1} := by simp [Cmd.vars]

example : BigStep copy start afterCopy := by
  rw [BigStep.assign_iff]
  rfl

example : BigStep (.seq copy (.ite same copy (.assign 1 (.var 2)))) start afterCopy := by
  refine .seq (.assign start 0 (.var 1)) (.iteTrue ?_ ?_)
  · simp [same]
  · simp [BigStep.assign_iff, afterCopy]

example : BigStep (.ite same (.assign 1 (.var 2)) copy) start afterCopy :=
  .iteFalse (by simp [same, start]) (.assign ..)

private theorem oneIteration : BigStep (.whileLoop same.not copy) start afterCopy := by
  refine .whileTrue ?_ (.assign ..) (.whileFalse ?_)
  · simp [same, start]
  · simp [same]

example : afterCopy 4 = start 4 :=
  oneIteration.eq_of_notMem_vars (by decide)

example : (Cmd.whileLoop same.not copy).IsQF :=
  ⟨BoundedFormula.IsQF.not (.of_isAtomic (.equal _ _)), trivial⟩

private abbrev quantified : Language.empty.Formula ℕ :=
  .all (.equal (.var (.inl 3)) (.var (.inr 0)))

example : (Cmd.whileLoop quantified copy).vars = {3, 0, 1} := by
  ext x
  simp [Cmd.vars, or_left_comm]

example : ¬ (Cmd.whileLoop quantified copy).IsQF := by
  intro h
  have hf : quantified.IsQF := h.1
  cases hf with
  | of_isAtomic h => cases h

example : (Cmd.whileLoop (⊤ : Language.empty.Formula ℕ) copy).Diverges start := by
  rintro ⟨t, h⟩
  generalize he : Cmd.whileLoop (⊤ : Language.empty.Formula ℕ) copy = c at h
  generalize start = s at h
  induction h with
  | whileFalse hg => cases he; exact hg (by simp)
  | whileTrue _ _ _ _ ih => cases he; exact ih rfl
  | _ => cases he

end Cslib.IMP.SyntacticVCG
