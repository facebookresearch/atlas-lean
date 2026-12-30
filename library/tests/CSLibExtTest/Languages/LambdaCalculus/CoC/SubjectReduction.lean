/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.CoC.SubjectReduction
import Mathlib.Logic.Relation

open MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
open ProgramVerification.CoCStrongNormalization

/-- The proposition `(λ (A : Prop). A) ⊥`, a beta redex, has type `Prop` in every well-formed
context. -/
private theorem typing_idProp_bot {Γ : List Tm} (hΓ : Wf Γ) :
    Typing Γ (.app (.lam (.srt .prop) (.var 0)) (.pi (.srt .prop) (.var 0))) (.srt .prop) := by
  have hProp : Typing Γ (.srt .prop) (.srt (.type 0)) := .srt hΓ .prop
  have hΓ' : Wf (.srt .prop :: Γ) := .cons hΓ hProp
  have hBot : Typing Γ (.pi (.srt .prop) (.var 0)) (.srt .prop) :=
    .pi hProp (Typing.var (A := .srt .prop) hΓ' rfl) (.prop (.type 0))
  have hId : Typing Γ (.lam (.srt .prop) (.var 0)) (.pi (.srt .prop) (.srt .prop)) :=
    .lam (.pi hProp (.srt hΓ' .prop) (.type 0 0)) (Typing.var (A := .srt .prop) hΓ' rfl)
  exact Typing.app hId hBot

-- A step at the root: the applied polymorphic identity reduces to the identity on falsity,
-- which keeps the type `Π (x : ⊥). ⊥`.
example :
    let bot := Tm.pi (.srt .prop) (.var 0)
    Typing [] (.lam bot (.var 0)) (.pi bot bot) :=
  subject_reduction _ _ _ _ typing_polyId_app step_polyId_app

-- A step inside an argument: in the polymorphic identity applied to `p = (λ (A : Prop). A) ⊥`,
-- the argument reduces to `⊥`, and the application keeps its type `Π (x : p). p`, which still
-- mentions the unreduced argument.
example :
    let bot := Tm.pi (.srt .prop) (.var 0)
    let p := Tm.app (.lam (.srt .prop) (.var 0)) bot
    Typing [] (.app (.lam (.srt .prop) (.lam (.var 0) (.var 0))) bot) (.pi p p) :=
  subject_reduction _ _ _ _ (Typing.app typing_polyId (typing_idProp_bot .nil))
    (.appArg _ (.beta (.srt .prop) (.var 0) _))

-- A step inside the domain of an abstraction, which changes the type of its bound variable:
-- `λ (x : (λ (A : Prop). A) ⊥). x` reduces to `λ (x : ⊥). x`, which keeps the type
-- `Π (x : (λ (A : Prop). A) ⊥). (λ (A : Prop). A) ⊥`.
example :
    let bot := Tm.pi (.srt .prop) (.var 0)
    let p := Tm.app (.lam (.srt .prop) (.var 0)) bot
    Typing [] (.lam bot (.var 0)) (.pi p p) := by
  intro bot p
  have hp : Typing [] p (.srt .prop) := typing_idProp_bot .nil
  have hw : Wf [p] := .cons .nil hp
  have hP : Typing [] (.pi p p) (.srt .prop) := .pi hp (typing_idProp_bot hw) (.prop .prop)
  exact subject_reduction _ _ _ _ (.lam hP (Typing.var (A := p) hw rfl))
    (.lamTy _ (.beta (.srt .prop) (.var 0) bot))

-- Typing is preserved along any number of steps.
example {Γ : List Tm} {t t' A : Tm} (h : Typing Γ t A) (hs : Relation.ReflTransGen Step t t') :
    Typing Γ t' A := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact subject_reduction _ _ _ _ ih hs

-- One parallel step contracts nested redexes: `(λ (x : Prop). (λ (y : Prop). y) x) ⊥` goes to `⊥`,
-- which takes two steps of beta reduction.
example :
    let bot := Tm.pi (.srt .prop) (.var 0)
    Par (.app (.lam (.srt .prop) (.app (.lam (.srt .prop) (.var 0)) (.var 0))) bot) bot :=
  .beta (.beta (.var 0) (.var 0)) (.pi (.srt .prop) (.var 0))

-- Church–Rosser: two reducts of one term have a common reduct.
example {t u v : Tm} (hu : Step t u) (hv : Step t v) :
    Relation.Join (Relation.ReflTransGen Par) u v :=
  (Conv.fwd (.bwd (.refl u) hu) hv).join
