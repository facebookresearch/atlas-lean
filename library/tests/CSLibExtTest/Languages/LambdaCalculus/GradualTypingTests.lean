/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.GradualTyping.Typing
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
import Mathlib.Data.List.Nodup

/-! # Tests for the gradually typed λ-calculus -/

namespace Cslib.Languages.LambdaCalculus.GradualTyping

local notation "ι" => (Stlc.Ty.base (some BaseTy.int) : GTy)
local notation "𝔹" => (Stlc.Ty.base (some BaseTy.bool) : GTy)

private inductive Prim : BaseTy → BaseTy → Type
  | inc : Prim .int .int

private def evalPrim {A B : BaseTy} : Prim A B → Literal A → Literal B
  | .inc, .int n => .int (n + 1)

private def sig : ConstSignature Prim := ⟨evalPrim⟩

private def inc {n : Nat} : Tm Prim n := .const (.prim Prim.inc)
private def num {n : Nat} (i : Int) : Tm Prim n := .const (.literal (.int i))
private def tt {n : Nat} : Tm Prim n := .const (.literal (.bool true))

-- Check the fixture's total interpretation independently of its use in the typing tests.
example : evalPrim Prim.inc (.int (-1)) = .int 0 := rfl

-- Type consistency is componentwise, and is not a transitive relation.
private theorem bool_not_consistent_int : ¬ Consistent 𝔹 ι := by
  intro h
  cases h

example : Consistent (.arr 𝔹 ⋆) (.arr ⋆ ι) := .arr (.unknown_right _) (.unknown_left _)

example : Consistent (.arr ⋆ ι) (.arr 𝔹 ⋆) := .arr (.unknown_left _) (.unknown_right _)

example : Consistent (.arr ι 𝔹) (.arr ι 𝔹) := .arr (.base .int) (.base .bool)

example : Consistent ι ⋆ ∧ Consistent ⋆ 𝔹 ∧ ¬ Consistent ι 𝔹 := by
  refine ⟨.unknown_right _, .unknown_left _, ?_⟩
  intro h
  cases h

example : IsStatic (.arr ι 𝔹) := .arr (.base _) (.base _)

example : ¬ IsStatic (.arr ι ⋆) := by
  intro h
  cases h with
  | arr _ h => cases h

-- Compute the concrete label lists before using the application rule.
example : (Tm.app 1 (Tm.lam ι (.app 2 inc (.var 0))) (num 2) : Tm Prim 0).labels = [1, 2] := by
  simp [inc, num]

-- The static abstraction has the same type in the two typing judgments.
example : HasType sig [] (.lam ι (.var 0)) (.arr ι ι) :=
  .lam (.var (Γ := [ι]) 0)

open Cslib.LambdaCalculus.LocallyNameless in
example : Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing
    ([] : Context Nat (Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty BaseTy))
    (Untyped.Term.abs (.bvar 0)) (.arrow (.base .int) (.base .int)) := by
  apply Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing.abs ∅
  intro x _
  exact .var (by rw [Context.haswellformed_def]; simp) (by simp)

-- A binder is added at the front: index one refers to the old entry.
example : HasType sig [𝔹] (.lam ι (.var 1)) (.arr ι 𝔹) :=
  .lam (.var (Γ := [ι, 𝔹]) 1)

private theorem inc_has_type {Γ : List GTy} : HasType sig Γ inc (.arr ι ι) :=
  HasType.const (sig := sig) (.prim (A := .int) (B := .int) Prim.inc)

private theorem num_has_type {Γ : List GTy} (i : Int) : HasType sig Γ (num i) ι :=
  .const (.literal (.int i))

-- The increment constant accepts an integer but rejects a boolean.
example : HasType sig [] (.app 0 inc (num 2)) ι :=
  .app inc_has_type (num_has_type 2) (funMatch_arr ι ι) (.base .int) (by simp [inc, num])

example (T : GTy) : ¬ HasType sig [] (.app 0 inc tt) T := by
  intro h
  cases h with
  | app hf ha hm hc _ =>
    cases hf
    cases ha
    rw [funMatch_arr, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact bool_not_consistent_int hc

-- A base-typed operator is never callable.
example (T : GTy) : ¬ HasType sig [] (.app 0 (num 0) (num 2)) T := by
  intro h
  cases h with
  | app hf _ hm _ _ =>
    cases hf
    rw [funMatch_base] at hm
    cases hm

-- An unknown operator accepts a boolean and produces the unknown type.
example : HasType sig [⋆] (.app 0 (.var 0) tt) ⋆ := by
  apply HasType.app (.var (Γ := [⋆]) 0) (.const (.literal (.bool true))) funMatch_unknown
  · exact .unknown_right _
  · simp

-- Keeping the two labels distinct makes the nested application typable.
example : HasType sig [] (.app 1 inc (.app 2 inc (num 2))) ι := by
  have hinner : HasType sig [] (.app 2 inc (num 2)) ι :=
    .app inc_has_type (num_has_type 2) (funMatch_arr ι ι) (.base .int) (by simp [inc, num])
  exact .app inc_has_type hinner (funMatch_arr ι ι) (.base .int) (by simp [inc, num])

example (T : GTy) : ¬ HasType sig [] (.app 1 inc (.app 1 inc (num 2))) T := by
  have hrepeat : ¬ [1, 1].Nodup := by decide
  intro h
  cases h with
  | app _ _ _ _ hl =>
    simp only [inc, num, Tm.labels_app, Tm.labels_const, List.nil_append] at hl
    exact hrepeat hl

end Cslib.Languages.LambdaCalculus.GradualTyping
