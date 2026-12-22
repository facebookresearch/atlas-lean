/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.BooleanPCF

/-!
# Tests for Boolean PCF reachability
-/

namespace Cslib.Languages.LambdaCalculus.BooleanPCF

example (M : {M : Expr // IsProgram M}) :
    M ∈ reachabilityProblem.val ↔ Relation.ReflTransGen Step M.val .fail :=
  reachabilityProblem.property M

-- Failure itself is a yes-instance at either base type, with no steps needed.
example (b : BaseTy) : ⟨.fail, b, .fail⟩ ∈ reachabilityProblem.val :=
  Relation.ReflTransGen.refl

-- Even a function that ignores its argument must evaluate it before returning.
example : ⟨.app (.lam .unit) .fail, .unit, .app (τ₂ := Ty.bool) (.lam .unit) .fail⟩ ∈
    reachabilityProblem.val :=
  Relation.ReflTransGen.single (.fail (.appR (.lam .unit) (.lam _) .hole))

-- Unfold a recursive function, substitute its argument and take the failing branch.
example : ⟨.app (.fix (.ite (.var 0) .ff .fail)) .ff, .bool,
    .app (.fix (.ite (.var rfl) .ff .fail)) .ff⟩ ∈ reachabilityProblem.val := by
  have unfoldFix : Step (.app (.fix (.ite (.var 0) .ff .fail)) .ff)
      (.app (.lam (.ite (.var 0) .ff .fail)) .ff) :=
    .ctx (.appL .hole .ff) (.fix (M := .ite (.var 0) .ff .fail))
  have beta : Step (.app (.lam (.ite (.var 0) .ff .fail)) .ff) (.ite .ff .ff .fail) :=
    .ctx .hole (.beta (M := .ite (.var 0) .ff .fail) .ff)
  exact (Relation.ReflTransGen.single unfoldFix).tail beta |>.tail (.ctx .hole .iteFalse)

-- The unit value is a program but cannot take even a first step towards failure.
example : ⟨.unit, .unit, .unit⟩ ∉ reachabilityProblem.val := by
  have notUnit {M N : Expr} (h : Step M N) : M ≠ .unit := by
    cases h with
    | ctx E h => cases E <;> cases h <;> simp [ECtx.fill]
    | fail E => cases E <;> simp [ECtx.fill]
  intro h
  rcases Relation.ReflTransGen.cases_head (show Steps .unit .fail from h) with h | ⟨_, hs, _⟩
  · cases h
  · exact notUnit hs rfl

end Cslib.Languages.LambdaCalculus.BooleanPCF
