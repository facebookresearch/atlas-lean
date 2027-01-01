/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.CoC.StrongNormalization

open MathlibExt.TheoryOfComputation.CoCStrongNormalizationWanted
open ProgramVerification.CoCStrongNormalization

-- The polymorphic identity applied to falsity, a beta redex, is strongly normalizing.
example :
    SN (.app (.lam (.srt .prop) (.lam (.var 0) (.var 0))) (.pi (.srt .prop) (.var 0))) :=
  strong_normalization _ _ _ typing_polyId_app

-- An open term: with `x : ⊥` in the context, `x ⊥` has type `⊥`. The impredicative product
-- `⊥ = Π (P : Prop). P` is instantiated by itself.
example :
    let bot := Tm.pi (.srt .prop) (.var 0)
    SN (.app (.var 0) bot) := by
  intro bot
  have hBot : ∀ {Γ : List Tm}, Wf Γ → Typing Γ bot (.srt .prop) := fun hΓ =>
    have hProp : Typing _ (.srt .prop) (.srt (.type 0)) := .srt hΓ .prop
    .pi hProp (Typing.var (A := .srt .prop) (.cons hΓ hProp) rfl) (.prop (.type 0))
  have hΓ : Wf [bot] := .cons .nil (hBot .nil)
  exact strong_normalization [bot] _ _ (Typing.app (Typing.var (A := bot) hΓ rfl) (hBot hΓ))

-- Types are terms: a product over a predicative universe is strongly normalizing.
example : SN (.pi (.srt (.type 3)) (.pi (.var 0) (.srt .prop))) := by
  have h₁ : Typing [] (.srt (.type 3)) (.srt (.type 4)) := .srt .nil (.type 3)
  have hΓ : Wf [.srt (.type 3)] := .cons .nil h₁
  have h₂ : Typing [.srt (.type 3)] (.var 0) (.srt (.type 3)) :=
    Typing.var (A := .srt (.type 3)) hΓ rfl
  exact strong_normalization _ _ _
    (.pi h₁ (.pi h₂ (.srt (.cons hΓ h₂) .prop) (.type 3 0)) (.type 4 (max 3 0)))

/-- A term that reduces to itself is not strongly normalizing. -/
private theorem not_sn_of_step_self {t : Tm} (h : Step t t) : ¬SN t := by
  intro hs
  induction hs with
  | intro t _ ih => exact ih t h h

-- The self-application of `λ (x : Prop). x x` reduces to itself, so it has no type in any context.
example (Γ : List Tm) (T : Tm) :
    let δ := Tm.lam (.srt .prop) (.app (.var 0) (.var 0))
    ¬Typing Γ (.app δ δ) T :=
  fun h => not_sn_of_step_self (.beta (.srt .prop) (.app (.var 0) (.var 0)) _)
    (strong_normalization _ _ _ h)
