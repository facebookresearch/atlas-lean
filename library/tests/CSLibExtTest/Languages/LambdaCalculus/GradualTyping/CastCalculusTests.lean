/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.GradualTyping.CastCalculus

/-! # Tests for the cast calculus and cast insertion -/

namespace Cslib.Languages.LambdaCalculus.GradualTyping

open CastCalculus (IsValue IsResult Frame Step)

/-- Two function constants: boolean negation and the zero test on integers. -/
private inductive Op : BaseTy → BaseTy → Type
  | not : Op .bool .bool
  | isZero : Op .int .bool

/-- The interpretation of the two function constants. -/
private def opSig : ConstSignature Op where
  eval
    | .not, .bool b => .bool (!b)
    | .isZero, .int n => .bool (n == 0)

local notation "INT" => (Stlc.Ty.base (some BaseTy.int) : GTy)
local notation "BOOL" => (Stlc.Ty.base (some BaseTy.bool) : GTy)
local notation "NOT" => (CastCalculus.Tm.const (Const.prim Op.not) : CastCalculus.Tm Op 0)
local notation "TRUE" => (CastCalculus.Tm.const (Const.literal (Literal.bool true)) :
  CastCalculus.Tm Op 0)
local notation "FALSE" => (CastCalculus.Tm.const (Const.literal (Literal.bool false)) :
  CastCalculus.Tm Op 0)
local notation "SEVEN" => (CastCalculus.Tm.const (Const.literal (Literal.int 7)) :
  CastCalculus.Tm Op 0)

/-! ## Ground types and values -/

example : IsGround BOOL := .base .bool

example : IsGround (.arr ⋆ ⋆) := .arr

example : ¬ IsGround ⋆ := by
  intro h
  cases h

example : ¬ IsGround (.arr BOOL ⋆) := by
  intro h
  cases h

-- An injection from a ground type is a value; an identity cast and blame are not.
example : IsValue (.cast SEVEN INT 0 ⋆) := .inject (.const _) (.base .int) 0

example : ¬ IsValue (.cast SEVEN INT 0 INT) := by
  intro h
  cases h

example : ¬ IsValue (.blame BOOL 4 : CastCalculus.Tm Op 0) := by
  intro h
  cases h

example : IsResult (.blame BOOL 4 : CastCalculus.Tm Op 0) := .blame _ _

-- A function cast between arrow types is a value, but not a cast into `?` from a non-ground arrow.
example : IsValue (.cast NOT (.arr BOOL BOOL) 1 (.arr ⋆ ⋆)) := .wrap (.const _) _ _ _ _ _

example : ¬ IsValue (.cast NOT (.arr BOOL BOOL) 1 ⋆) := by
  intro h
  cases h with
  | inject _ hG => cases hG

/-! ## Typing of the cast calculus -/

example : CastCalculus.HasType [] (.blame (.arr INT BOOL) 7 : CastCalculus.Tm Op 0)
    (.arr INT BOOL) :=
  .blame _ _

-- A cast between inconsistent types has no type.
example (T : GTy) : ¬ CastCalculus.HasType [] (.cast SEVEN INT 0 BOOL) T := by
  intro h
  cases h with
  | cast _ hc => cases hc

-- An application needs the argument type to be exactly the domain.
example (T : GTy) : ¬ CastCalculus.HasType [] (.app NOT (.cast TRUE BOOL 0 ⋆)) T := by
  intro h
  cases h with
  | app hf hg =>
    cases hf
    cases hg

/-! ## Cast insertion -/

-- A statically typed application gets identity casts carrying its label.
example : CastInsertion [] (.app 5 (.const (.prim Op.not)) (.const (.literal (.bool true))))
    (.app (.cast NOT (.arr BOOL BOOL) 5 (.arr BOOL BOOL)) (.cast TRUE BOOL 5 BOOL)) BOOL :=
  .app (.const _) (.const _) (funMatch_arr _ _) (.base .bool) (by simp)

-- An operator of unknown type is cast to `? → ?` and the argument to `?`.
example : CastInsertion (Prim := Op) [⋆] (.app 3 (.var 0) (.const (.literal (.bool true))))
    (.app (.cast (.var 0) ⋆ 3 (.arr ⋆ ⋆)) (.cast (.const (.literal (.bool true))) BOOL 3 ⋆)) ⋆ :=
  .app (.var (Γ := [⋆]) 0) (.const _) funMatch_unknown (.unknown_right _) (by simp)

-- A constant of base type in function position has no cast insertion.
example (f : CastCalculus.Tm Op 0) (T : GTy) :
    ¬ CastInsertion [] (.app 0 (.const (.literal (.int 1))) (.const (.literal (.int 2)))) f T := by
  intro h
  cases h with
  | app h₁ _ hm _ _ =>
    cases h₁
    rw [funMatch_base] at hm
    cases hm

/-! ## Reduction -/

-- The rule for function constants applies the interpretation.
example : Step opSig (.app (.const (.prim Op.isZero)) (.const (.literal (.int 0)))) TRUE :=
  .delta Op.isZero (.int 0)

-- A projection to the injected ground type succeeds.
example : Step opSig (.cast (.cast SEVEN INT 1 ⋆) ⋆ 2 INT) SEVEN :=
  .succeed (.const _) (.base .int) 1 2

-- A projection to another ground type fails and blames the projection's label.
example : Step opSig (.cast (.cast SEVEN INT 1 ⋆) ⋆ 2 BOOL) (.blame BOOL 2) :=
  .fail (.const _) (.base .int) (.base .bool) (by decide) 1 2

-- A cast into `?` from a function type other than `? → ?` goes through `? → ?`.
example : Step opSig (.cast NOT (.arr BOOL BOOL) 6 ⋆)
    (.cast (.cast NOT (.arr BOOL BOOL) 6 (.arr ⋆ ⋆)) (.arr ⋆ ⋆) 6 ⋆) :=
  .ground (.const _) .arr (by decide) (by decide) (.arr (.unknown_right _) (.unknown_right _)) 6

-- Blame in argument position replaces the application, at the function's result type.
example : Step opSig (.app NOT (.blame BOOL 2)) (.blame BOOL 2) :=
  .blame (F := .appRight NOT (.const _)) (.appRight (.const _)) 2

/-! ## Evaluation -/

-- `(not true)` with label 5 evaluates to `false`: the identity casts vanish and `not` applies.
example : Evaluates opSig (.app 5 (.const (.prim Op.not)) (.const (.literal (.bool true))))
    FALSE := by
  have hnot : IsValue (.cast NOT (.arr BOOL BOOL) 5 (.arr BOOL BOOL)) := .wrap (.const _) _ _ _ _ _
  have s₁ : Step opSig (.app (.cast NOT (.arr BOOL BOOL) 5 (.arr BOOL BOOL)) (.cast TRUE BOOL 5 BOOL))
      (.app (.cast NOT (.arr BOOL BOOL) 5 (.arr BOOL BOOL)) TRUE) :=
    .cong (.appRight _ hnot) (.idBase (.const _) .bool 5)
  have s₂ : Step opSig (.app (.cast NOT (.arr BOOL BOOL) 5 (.arr BOOL BOOL)) TRUE)
      (.cast (.app NOT (.cast TRUE BOOL 5 BOOL)) BOOL 5 BOOL) :=
    .appCast (.const _) (.const _) _ _ _ _ 5
  have s₃ : Step opSig (.cast (.app NOT (.cast TRUE BOOL 5 BOOL)) BOOL 5 BOOL)
      (.cast (.app NOT TRUE) BOOL 5 BOOL) :=
    .cong (.cast BOOL 5 BOOL) (.cong (.appRight _ (.const _)) (.idBase (.const _) .bool 5))
  have s₄ : Step opSig (.cast (.app NOT TRUE) BOOL 5 BOOL) (.cast FALSE BOOL 5 BOOL) :=
    .cong (.cast BOOL 5 BOOL) (.delta Op.not (.bool true))
  have s₅ : Step opSig (.cast FALSE BOOL 5 BOOL) FALSE := .idBase (.const _) .bool 5
  exact ⟨.value (.const _), _, _,
    .app (.const _) (.const _) (funMatch_arr _ _) (.base .bool) (by simp),
    .head s₁ (.head s₂ (.head s₃ (.head s₄ (.single s₅))))⟩

/-- The body `not x` with label 2 of the abstraction below, after cast insertion. -/
private def notVarBody : CastCalculus.Tm Op 1 :=
  .app (.cast (.const (.prim Op.not)) (.arr BOOL BOOL) 2 (.arr BOOL BOOL)) (.cast (.var 0) ⋆ 2 BOOL)

-- Applying `λx:?. (not x)` to `7` (labels 1 outside, 2 inside) blames label 2: the integer
-- injected into `?` is projected to `bool` inside the body.
example : Evaluates opSig
    (.app 1 (.lam ⋆ (.app 2 (.const (.prim Op.not)) (.var 0))) (.const (.literal (.int 7))))
    (.blame BOOL 2) := by
  have hin : CastInsertion [] (.app 1 (.lam ⋆ (.app 2 (.const (.prim Op.not)) (.var 0)))
      (.const (.literal (.int 7))))
      (.app (.cast (.lam ⋆ notVarBody) (.arr ⋆ BOOL) 1 (.arr ⋆ BOOL)) (.cast SEVEN INT 1 ⋆)) BOOL :=
    .app (.lam (.app (.const _) (.var (Γ := [⋆]) 0) (funMatch_arr _ _) (.unknown_left _)
      (by simp))) (.const _) (funMatch_arr _ _) (.unknown_right _) (by simp)
  have hv : IsValue (.cast SEVEN INT 1 ⋆) := .inject (.const _) (.base .int) 1
  have hwrap : IsValue (.cast NOT (.arr BOOL BOOL) 2 (.arr BOOL BOOL)) :=
    .wrap (.const _) _ _ _ _ _
  have s₁ : Step opSig
      (.app (.cast (.lam ⋆ notVarBody) (.arr ⋆ BOOL) 1 (.arr ⋆ BOOL)) (.cast SEVEN INT 1 ⋆))
      (.cast (.app (.lam ⋆ notVarBody) (.cast (.cast SEVEN INT 1 ⋆) ⋆ 1 ⋆)) BOOL 1 BOOL) :=
    .appCast (.lam _ _) hv _ _ _ _ 1
  have s₂ : Step opSig
      (.cast (.app (.lam ⋆ notVarBody) (.cast (.cast SEVEN INT 1 ⋆) ⋆ 1 ⋆)) BOOL 1 BOOL)
      (.cast (.app (.lam ⋆ notVarBody) (.cast SEVEN INT 1 ⋆)) BOOL 1 BOOL) :=
    .cong (.cast BOOL 1 BOOL) (.cong (.appRight _ (.lam _ _)) (.idStar hv 1))
  have s₃ : Step opSig (.cast (.app (.lam ⋆ notVarBody) (.cast SEVEN INT 1 ⋆)) BOOL 1 BOOL)
      (.cast (.app (.cast NOT (.arr BOOL BOOL) 2 (.arr BOOL BOOL))
        (.cast (.cast SEVEN INT 1 ⋆) ⋆ 2 BOOL)) BOOL 1 BOOL) :=
    .cong (.cast BOOL 1 BOOL) (.beta hv)
  have s₄ : Step opSig
      (.cast (.app (.cast NOT (.arr BOOL BOOL) 2 (.arr BOOL BOOL))
        (.cast (.cast SEVEN INT 1 ⋆) ⋆ 2 BOOL)) BOOL 1 BOOL)
      (.cast (.app (.cast NOT (.arr BOOL BOOL) 2 (.arr BOOL BOOL)) (.blame BOOL 2)) BOOL 1 BOOL) :=
    .cong (.cast BOOL 1 BOOL)
      (.cong (.appRight _ hwrap) (.fail (.const _) (.base .int) (.base .bool) (by decide) 1 2))
  have s₅ : Step opSig
      (.cast (.app (.cast NOT (.arr BOOL BOOL) 2 (.arr BOOL BOOL)) (.blame BOOL 2)) BOOL 1 BOOL)
      (.cast (.blame BOOL 2) BOOL 1 BOOL) :=
    .cong (.cast BOOL 1 BOOL) (.blame (F := .appRight _ hwrap)
      (.appRight (.cast (.const _) (Consistent.refl _))) 2)
  have s₆ : Step opSig (.cast (.blame BOOL 2) BOOL 1 BOOL) (.blame BOOL 2) :=
    .blame (F := .cast BOOL 1 BOOL) (.cast (Consistent.refl _)) 2
  exact ⟨.blame _ _, _, _, hin,
    .head s₁ (.head s₂ (.head s₃ (.head s₄ (.head s₅ (.single s₆)))))⟩

/-! ## Divergence -/

/-- The translation of `λx:?. (x x)` with label `ℓ`. -/
private def selfApp (ℓ : Nat) : CastCalculus.Tm Op 0 :=
  .lam ⋆ (.app (.cast (.var 0) ⋆ ℓ (.arr ⋆ ⋆)) (.cast (.var 0) ⋆ ℓ ⋆))

/-- The second self-application injected into `?`, the argument after the first step. -/
private def injected : CastCalculus.Tm Op 0 := .cast (selfApp 2) (.arr ⋆ ⋆) 3 ⋆

/-- The three terms that the reduction of `Ω` below repeats forever. -/
private def omegaLoop : ℕ → CastCalculus.Tm Op 0
  | 0 => .cast (.app (selfApp 2) injected) ⋆ 3 ⋆
  | 1 => .cast (.app (.cast injected ⋆ 2 (.arr ⋆ ⋆)) (.cast injected ⋆ 2 ⋆)) ⋆ 3 ⋆
  | _ => .cast (.app (selfApp 2) (.cast injected ⋆ 2 ⋆)) ⋆ 3 ⋆

/-- The reduction sequence of `Ω`: five steps into the loop, then the loop. -/
private def omegaRun : ℕ → CastCalculus.Tm Op 0
  | 0 => .app (.cast (selfApp 1) (.arr ⋆ ⋆) 3 (.arr ⋆ ⋆)) injected
  | 1 => .cast (.app (selfApp 1) (.cast injected ⋆ 3 ⋆)) ⋆ 3 ⋆
  | 2 => .cast (.app (selfApp 1) injected) ⋆ 3 ⋆
  | 3 => .cast (.app (.cast injected ⋆ 1 (.arr ⋆ ⋆)) (.cast injected ⋆ 1 ⋆)) ⋆ 3 ⋆
  | 4 => .cast (.app (selfApp 2) (.cast injected ⋆ 1 ⋆)) ⋆ 3 ⋆
  | n + 5 => omegaLoop (n % 3)

private theorem isValue_selfApp (ℓ : Nat) : IsValue (selfApp ℓ) := .lam _ _

private theorem isValue_injected : IsValue injected := .inject (isValue_selfApp 2) .arr 3

private theorem omegaLoop_step (k : ℕ) (hk : k < 3) :
    Step opSig (omegaLoop k) (omegaLoop ((k + 1) % 3)) := by
  match k, hk with
  | 0, _ => exact .cong (.cast ⋆ 3 ⋆) (.beta isValue_injected)
  | 1, _ =>
    exact .cong (.cast ⋆ 3 ⋆) (.cong (.appLeft _) (.succeed (isValue_selfApp 2) .arr 3 2))
  | 2, _ =>
    exact .cong (.cast ⋆ 3 ⋆) (.cong (.appRight _ (isValue_selfApp 2)) (.idStar isValue_injected 2))

private theorem omegaRun_step (i : ℕ) : Step opSig (omegaRun i) (omegaRun (i + 1)) := by
  match i with
  | 0 => exact .appCast (isValue_selfApp 1) isValue_injected _ _ _ _ 3
  | 1 =>
    exact .cong (.cast ⋆ 3 ⋆) (.cong (.appRight _ (isValue_selfApp 1)) (.idStar isValue_injected 3))
  | 2 => exact .cong (.cast ⋆ 3 ⋆) (.beta isValue_injected)
  | 3 =>
    exact .cong (.cast ⋆ 3 ⋆) (.cong (.appLeft _) (.succeed (isValue_selfApp 2) .arr 3 1))
  | 4 =>
    exact .cong (.cast ⋆ 3 ⋆) (.cong (.appRight _ (isValue_selfApp 2)) (.idStar isValue_injected 1))
  | n + 5 =>
    have h := omegaLoop_step (n % 3) (Nat.mod_lt _ (by decide))
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h

-- `Ω = (λx:?. (x x)) (λx:?. (x x))`, with labels 1 and 2 inside and 3 outside, diverges.
example : Diverges opSig
    (.app 3 (.lam ⋆ (.app 1 (.var 0) (.var 0))) (.lam ⋆ (.app 2 (.var 0) (.var 0)))) := by
  have hself (ℓ : Nat) : CastInsertion (Prim := Op) [⋆] (.app ℓ (.var 0) (.var 0))
      (.app (.cast (.var 0) ⋆ ℓ (.arr ⋆ ⋆)) (.cast (.var 0) ⋆ ℓ ⋆)) ⋆ :=
    .app (.var (Γ := [⋆]) 0) (.var (Γ := [⋆]) 0) funMatch_unknown (.unknown_left _) (by simp)
  exact ⟨_, _, .app (.lam (hself 1)) (.lam (hself 2)) (funMatch_arr _ _) (.unknown_right _)
    (by simp), omegaRun, rfl, omegaRun_step⟩

end Cslib.Languages.LambdaCalculus.GradualTyping
