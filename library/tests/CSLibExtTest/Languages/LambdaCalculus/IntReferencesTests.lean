/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.IntReferences

/-! # Tests for the ML fragment with integer references -/

namespace CSLibExtTest.Languages.LambdaCalculus.IntReferencesTests

open Cslib.Languages.LambdaCalculus.IntReferences

-- Value identifiers are natural numbers here.
private abbrev E := Exp ℕ

-- The empty state and the state storing `1` at location `0`.
private def s₀ : State := ∅
private def s₁ : State := s₀.insert 0 1

-- `ref 1` allocates the fresh location `0`.
private theorem eval_ref : Eval s₀ (.ref (.int 1) : E) (.loc 0) s₁ :=
  .ref (.val (.int 1)) Finmap.notMem_empty

-- `0 := !0 + 1` increments the integer stored at location `0`.
example : Eval s₁ (.assign (.loc 0) (.add (.deref (.loc 0)) (.int 1)) : E) .unit (s₁.insert 0 2) :=
  .assign (.val (.loc 0)) (.add (.deref (.val (.loc 0)) (Finmap.lookup_insert s₀)) (.val (.int 1)))

-- Distinct locations are not equal.
example : Eval s₁ (.locEq (.loc 0) (.loc 1) : E) (.bool false) s₁ :=
  .locEq (.val (.loc 0)) (.val (.loc 1))

-- The first and second components of a pair.
example : Eval s₀ (.fst (.pair (.int 3) (.bool true)) : E) (.int 3) s₀ :=
  .fst (.val (.pair (.int 3) (.bool true)))

example : Eval s₀ (.snd (.pair (.int 3) (.bool true)) : E) (.bool true) s₀ :=
  .snd (.val (.pair (.int 3) (.bool true)))

-- A pair evaluates its components from left to right.
example : Eval s₀ (.pair (.add (.int 1) (.int 1)) (.sub (.int 1) (.int 3)) : E)
    (.pair (.int 2) (.int (-2))) s₀ :=
  .pair (.add (.val (.int 1)) (.val (.int 1))) (.sub (.val (.int 1)) (.val (.int 3)))

-- `if 1 = 1 then 2 else 3` evaluates to `2`, and `if 1 = 0 then 2 else 3` to `3`.
example : Eval s₀ (.ite (.eq (.int 1) (.int 1)) (.int 2) (.int 3) : E) (.int 2) s₀ :=
  .iteTrue (.eq (.val (.int 1)) (.val (.int 1))) (.val (.int 2))

example : Eval s₀ (.ite (.eq (.int 1) (.int 0)) (.int 2) (.int 3) : E) (.int 3) s₀ :=
  .iteFalse (.eq (.val (.int 1)) (.val (.int 0))) (.val (.int 3))

-- `0 := 5; !0` stores `5` at location `0` and reads it back.
example : Eval s₁ (.seq (.assign (.loc 0) (.int 5)) (.deref (.loc 0)) : E) (.int 5)
    (s₁.insert 0 5) :=
  .seq (.assign (.val (.loc 0)) (.val (.int 5))) (.deref (.val (.loc 0)) (Finmap.lookup_insert _))

-- `let x = 1 in x + 1` evaluates to `2`.
example : Eval s₀ (.letIn 0 (.int 1) (.add (.var 0) (.int 1)) : E) (.int 2) s₀ := by
  refine .letIn (.val (.int 1)) ?_
  simp +decide only [Exp.subst_add, Exp.subst_var, Exp.subst_int, ↓reduceIte]
  exact .add (.val (.int 1)) (.val (.int 1))

-- The recursive function `fun f = (x : int) → if x = 0 then 0 else f (x - 1)` has type
-- `int → int`, so it is a program of that type.
private def countdown : E :=
  .recFn 0 1 .int (.ite (.eq (.var 1) (.int 0)) (.int 0) (.app (.var 0) (.sub (.var 1) (.int 1))))

-- It is closed, so it is a closed canonical form.
private theorem countdown_closed : countdown.Closed := by
  simp only [countdown, Exp.closed_def, Exp.fv_recFn, Exp.fv_ite, Exp.fv_eq, Exp.fv_app,
    Exp.fv_sub, Exp.fv_var, Exp.fv_int]
  decide

example : Canonical countdown :=
  .recFn countdown_closed

-- `countdown 1` evaluates to `0`; each application substitutes the argument for `x` and then the
-- function itself for `f`.
example : Eval s₀ (.app countdown (.int 1)) (.int 0) s₀ := by
  refine .appRecFn (.val (.recFn countdown_closed)) (.val (.int 1)) ?_
  simp +decide only [Exp.subst_ite, Exp.subst_eq, Exp.subst_app, Exp.subst_sub, Exp.subst_var,
    Exp.subst_int, ↓reduceIte]
  refine .iteFalse (.eq (.val (.int 1)) (.val (.int 0))) ?_
  refine .appRecFn (.val (.recFn countdown_closed)) (.sub (.val (.int 1)) (.val (.int 1))) ?_
  simp +decide only [Exp.subst_ite, Exp.subst_eq, Exp.subst_app, Exp.subst_sub, Exp.subst_var,
    Exp.subst_int, ↓reduceIte]
  exact .iteTrue (.eq (.val (.int _)) (.val (.int 0))) (.val (.int 0))

example : countdown ∈ Prog (.arr .int .int) := by
  rw [mem_prog_iff]
  refine .recFn (.ite (.eq (.var (by simp)) .int) .int
    (.app (.var (by simp)) (.sub (.var ?_) .int)))
  simp

-- Evaluation preserves types: `ref 1` has type `int ref`, and so does its value.
example : HasType (fun _ => none) (.loc 0 : E) .intRef :=
  eval_ref.preservation (.ref .int)

-- The domain of the state only grows.
example : s₀.keys ⊆ s₁.keys :=
  eval_ref.keys_subset

-- Every result of evaluation is a closed canonical form.
example : Canonical (.loc 0 : E) :=
  eval_ref.canonical

end CSLibExtTest.Languages.LambdaCalculus.IntReferencesTests
