/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.FOmega.FullNormalization
import CSLibExt.Languages.LambdaCalculus.FOmega.Parametricity

/-! # Full Fω normalization: open redexes, annotations and higher kinds -/

open Cslib.Languages.LambdaCalculus.FOmega
open Cslib.Languages.LambdaCalculus.FOmega.FullNormalization

variable {Δ : List Kind} {m : Nat} (A : Ty Δ .star)

-- An argument need not be a value, even beneath two unapplied binders.
example : Beta (m := 0) (Δ := [])
    (.tabs (κ := .star) (.lam (.var .zero) (.app (.lam (.var .zero) (.var 0)) (.var 0))))
    (.tabs (κ := .star) (.lam (.var .zero) (.var 0))) :=
  .tabs (.lam _ (.beta (.var 0) (.var 0)))

-- Type instantiation changes the annotation but not the erased term.
example : Beta (m := m) (.tapp (.tabs (.lam (.var .zero) (.var 0))) A) (.lam A (.var 0)) :=
  .tybeta (.lam (.var .zero) (.var 0)) A

example : Beta (m := m) (.lam (.app (.lam (.var .zero)) A) (.var 0)) (.lam A (.var 0)) :=
  .lamAnn _ (.beta (.var .zero) A)

example {κ : Kind} (f : Tm Δ m) (B : Ty Δ κ) :
    Beta (.tapp f (.app (.lam (.var .zero)) B)) (.tapp f B) :=
  .tappAnn f (.beta (.var .zero) B)

example {f g a b : Tm Δ m} (hf : Beta f g) (ha : Beta a b) :
    Beta (.app f a) (.app g a) ∧ Beta (.app f a) (.app f b) ∧ Beta (.tapp f A) (.tapp g A) :=
  ⟨.left hf a, .right f ha, .tapp hf A⟩

example (Γ : Ctx Δ m) : Relation.SN Beta (higherId (Δ := Δ) (m := m)) ∧
    Relation.SN Ty.Step (higherIdType (Δ := Δ)) :=
  full_beta_strong_normalization.1 Γ _ _ (higherId_typed Γ)

example (Γ : Ctx Δ m) (F : Ty Δ (.arrow .star .star)) :
    Relation.SN Beta (Tm.tapp (m := m) higherId F) :=
  (full_beta_strong_normalization.1 Γ _ _ (.tapp (higherId_typed Γ))).1

-- The join itself normalizes to the variable, not just to some common reduct.
example {κ : Kind} (x : KVar Δ κ) (B : Ty Δ κ) (h : Ty.Conv (.var x) B) :
    Ty.Steps (Ty.Conv.join h).choose (.var x) := by
  obtain ⟨n, hx, _, hj, _⟩ := (full_beta_strong_normalization.2 (.var x)).2.2.2 B h
  have hv : Relation.Normal Ty.Step (Ty.var x) := by
    rintro ⟨_, hs⟩
    cases hs
  rwa [← hv.reflTransGen_eq hx] at hj
