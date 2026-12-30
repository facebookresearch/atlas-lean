/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.ArrowFree

/-!
# Tests for F-sub without function types

Over natural-number variables: in the empty context the top type is a subtype of itself; in the
context `0 <: ⊤` the variable `0` is a subtype of the top type, by the rule F-Tvar', and of itself,
by the rule F-VarRefl; in the empty context `∀ X <: ⊤. ⊤` is a subtype of itself, by the rule F-All;
the top type is not a subtype of a variable; and the function type `⊤ → ⊤`, which is not a type of
the fragment, is not a subtype of the top type in the empty context. The triple of the first
judgment lies in the subtyping problem.
-/

namespace CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Fsub.ArrowFree

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty
open Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree

/-- The empty context has no bindings, so it is a context without function types. -/
private theorem envIsArrowFree_nil : EnvIsArrowFree ([] : Env ℕ) := by
  rw [envIsArrowFree_iff]
  simp

/-- The context `0 <: ⊤` is a context without function types. -/
private theorem envIsArrowFree_single : EnvIsArrowFree ([⟨0, Binding.sub top⟩] : Env ℕ) := by
  rw [envIsArrowFree_iff]
  simp only [List.mem_singleton, forall_eq]
  exact ⟨top, rfl, IsArrowFree.top⟩

/-- The context `0 <: ⊤` is well formed. -/
private theorem wf_single : Env.Wf ([⟨0, Binding.sub top⟩] : Env ℕ) :=
  Env.Wf.sub Env.Wf.empty Ty.Wf.top (by simp [Cslib.LambdaCalculus.LocallyNameless.Context.dom])

/-- In the empty context, the top type is a subtype of itself. -/
theorem top_sub_top : SubMinus ([] : Env ℕ) top top :=
  SubMinus.top Env.Wf.empty envIsArrowFree_nil Ty.Wf.top IsArrowFree.top

/-- In the context `0 <: ⊤`, the variable `0` is a subtype of the top type, by the rule F-Tvar'
through its bound. -/
theorem fvar_sub_top : SubMinus ([⟨0, Binding.sub top⟩] : Env ℕ) (fvar 0) top :=
  SubMinus.trans_tvar (by simp [List.dlookup])
    (SubMinus.top wf_single envIsArrowFree_single Ty.Wf.top IsArrowFree.top)

/-- In the context `0 <: ⊤`, the variable `0` is a subtype of itself, by the rule F-VarRefl. -/
theorem fvar_sub_fvar : SubMinus ([⟨0, Binding.sub top⟩] : Env ℕ) (fvar 0) (fvar 0) :=
  SubMinus.refl_tvar wf_single envIsArrowFree_single (Ty.Wf.var
    (show Binding.sub (top : Ty ℕ) ∈ ([⟨0, Binding.sub top⟩] : Env ℕ).dlookup 0 by
      simp [List.dlookup]))

/-- In the empty context, `∀ X <: ⊤. ⊤` is a subtype of itself, by the rule F-All: the bounds are
related by the rule F-Top, and so are the bodies opened at any variable `X` bound by `X <: ⊤`. -/
theorem all_sub_all : SubMinus ([] : Env ℕ) (all top top) (all top top) := by
  refine SubMinus.all ∅ top_sub_top fun X _ => ?_
  have hwf : Env.Wf ([⟨X, Binding.sub top⟩] : Env ℕ) :=
    Env.Wf.sub Env.Wf.empty Ty.Wf.top (by simp [Cslib.LambdaCalculus.LocallyNameless.Context.dom])
  have henv : EnvIsArrowFree ([⟨X, Binding.sub top⟩] : Env ℕ) := by
    rw [envIsArrowFree_iff]
    simp only [List.mem_singleton, forall_eq]
    exact ⟨top, rfl, IsArrowFree.top⟩
  exact SubMinus.top hwf henv Ty.Wf.top IsArrowFree.top

/-- In every context, the top type is not a subtype of a variable. -/
theorem not_top_sub_fvar (Γ : Env ℕ) (X : ℕ) : ¬ SubMinus Γ top (fvar X) := by
  intro h
  cases h

/-- In the empty context, the function type `⊤ → ⊤` is not a subtype of the top type: it is not a
type without function types. -/
theorem not_arrow_sub_top : ¬ SubMinus ([] : Env ℕ) (arrow top top) top := by
  intro h
  cases h with
  | top _ _ _ harrow => cases harrow

/-- The triple of the empty context and the top type twice lies in the subtyping problem. -/
theorem top_top_mem_subtypingProblem : (([] : Env ℕ), top, top) ∈ subtypingProblem :=
  (mem_subtypingProblem _ _ _).2 top_sub_top

end CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Fsub.ArrowFree
