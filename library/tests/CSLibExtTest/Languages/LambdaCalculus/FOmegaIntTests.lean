/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.FOmegaInt

/-! # Derivations in F-omega with type intervals -/

open Cslib.Languages.LambdaCalculus.FOmegaInt

-- Even an inconsistent interval can bind a variable. Projecting its bounds collapses subtyping.
example : declarativeSystem.val.isSubtype [.kd (.intv .top .bot)] .top .bot .star := by
  have r := declarativeSystem.property.1.closed
  have k := r.wf_intv (r.k_top r.c_empty) (r.k_bot r.c_empty)
  have x : declarativeSystem.val.hasKind [.kd (.intv .top .bot)] (.var 0) (.intv .top .bot) :=
    r.k_var (r.c_kd r.c_empty k) rfl
  obtain ⟨_, lo, hi⟩ := (declarativeSystem.property.2.2.2 _ _ _ _).mp x
  exact r.st_trans lo hi

-- The type-level identity applied to top belongs to the singleton interval top..top.
example : declarativeSystem.val.hasKind [] (.app (.lam .star (.var 0)) .top) (.intv .top .top) := by
  have r := declarativeSystem.property.1.closed
  have top := r.k_top r.c_empty
  have star := r.wf_intv (r.k_bot r.c_empty) top
  have x : declarativeSystem.val.hasKind [.kd .star] (.var 0) .star :=
    r.k_var (r.c_kd r.c_empty star) rfl
  have eq : declarativeSystem.val.typeEq [] (.app (.lam .star (.var 0)) .top) .top .star :=
    r.st_antiSym (r.st_beta₁ x top) (r.st_beta₂ x top)
  obtain ⟨hi, lo⟩ := (declarativeSystem.property.2.2.1 _ _ _ _).mp eq
  exact (declarativeSystem.property.2.2.2 _ _ _ _).mpr ⟨r.k_app (r.k_abs star x) top, lo, hi⟩

-- The term-level polymorphic identity uses both kinds of binding in a single context.
example : declarativeSystem.val.hasType [] (.tlam .star (.lam (.var 0) (.var 0)))
    (.all .star (.arr (.var 0) (.var 0))) := by
  have r := declarativeSystem.property.1.closed
  have star := r.wf_intv (r.k_bot r.c_empty) (r.k_top r.c_empty)
  have g := r.c_kd r.c_empty star
  have x : declarativeSystem.val.hasKind [.kd .star] (.var 0) .star := r.k_var g rfl
  exact r.t_tabs star (r.t_abs x x (r.t_var (r.c_tp g x) rfl))

-- Test leastness against a bundle that checks only the lookup of a bare term variable.
example (A : Ty) : ¬ declarativeSystem.val.hasType [] (.var 0) A := by
  let T : Judgments := { declarativeSystem.val with
    hasType := fun (Γ : Ctx) (t : Tm) _ => ∀ n, t = Tm.var n → ∃ B, Γ.lookup n = some (.tp B) }
  have closed : T.Closed := {
    declarativeSystem.property.1.closed with
    t_var := by
      intro Γ x B _ hx n e
      cases e
      exact ⟨B, hx⟩
    t_abs := fun _ _ _ _ e => nomatch e
    t_app := fun _ _ _ e => nomatch e
    t_tabs := fun _ _ _ e => nomatch e
    t_tapp := fun _ _ _ e => nomatch e
    t_sub := fun t _ => t }
  obtain ⟨_, _, _, _, _, _, _, typing⟩ := declarativeSystem.property.1.least T closed
  intro h
  obtain ⟨_, he⟩ := typing _ _ _ h 0 rfl
  cases he
