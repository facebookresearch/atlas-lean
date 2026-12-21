/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax

/-!
# Bidirectional typing for unit and arrows

Raw terms with de Bruijn variables, unit, unannotated abstractions, applications and
ascriptions are typed by two mutually defined judgments: checking a term against a type and
synthesizing a type for a term. Variables, ascriptions and applications synthesize; unit and
abstractions check; and a term checks against any type it synthesizes.

## Main definitions

* `Synth`, `Check`: the synthesis and checking judgments, defined together by their six rules.
* `bidirectionalTyping_unitAndArrows`: the bidirectional typing system they form, with the
  characterizations `synth_iff` and `check_iff`.

## Implementation notes

The judgments are a mutual inductive definition. The two characterizations of `TypingSystem`
hold by inversion of the derivations, case by case.

## References

* [J. Dunfield and N. Krishnaswami, *Bidirectional typing*
  (§2, Figure 1)][dunfield2021bidirectional]
-/

public section

namespace Cslib.Languages.LambdaCalculus.Stlc.Bidirectional

/-- Raw terms with de Bruijn variables, unit, unannotated abstractions, applications, and
ascriptions. Ascription types are built from the unit type and arrows. -/
inductive Expr where
  | var : Nat → Expr
  | unit : Expr
  | lam : Expr → Expr
  | app : Expr → Expr → Expr
  | ascribe : Expr → Ty Unit → Expr

/-- A bidirectional typing system: a checking relation `Γ ⊢ e ⇐ B` and a synthesis relation
`Γ ⊢ e ⇒ B` on a context `Γ`, a raw term `e` and a type `B`, satisfying exactly these rules.
A variable synthesizes its context type; an ascription `(e : A)` synthesizes `A` when `e` checks
against `A`; an application `f u` synthesizes `B` when `f` synthesizes `A → B` and `u` checks
against `A`. Unit checks against the unit type; an abstraction `λ. e` checks against `A → C`
when `e` checks against `C` in the context extended by `A`; and a term checks against `B` when it
synthesizes `B`. No other judgment holds: in particular unit and abstractions never synthesize.
Contexts list the types of distinct de Bruijn variables; index zero denotes the most recently
bound variable. Extending by `A :: Γ` introduces a fresh binder and shifts outer indices,
representing named terms up to renaming of bound variables. -/
structure TypingSystem where
  check : List (Ty Unit) → Expr → Ty Unit → Prop
  synth : List (Ty Unit) → Expr → Ty Unit → Prop
  synth_iff : ∀ (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit),
    synth Γ e B ↔ match e with
      | .var x => Γ[x]? = some B
      | .unit => False
      | .lam _ => False
      | .app f u => ∃ A : Ty Unit, synth Γ f (.arr A B) ∧ check Γ u A
      | .ascribe e A => check Γ e A ∧ A = B
  check_iff : ∀ (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit),
    check Γ e B ↔
      (match e, B with
        | .unit, .base () => True
        | .lam body, .arr A C => check (A :: Γ) body C
        | _, _ => False) ∨
      ∃ A : Ty Unit, synth Γ e A ∧ A = B

-- These fields move unchanged from the wanted module; the structure's docstring describes them.
attribute [nolint docBlame] TypingSystem.check TypingSystem.synth

mutual

-- The synthesis judgment `Γ ⊢ e ⇒ B`, by its three rules.
@[nolint docBlame]
inductive Synth : List (Ty Unit) → Expr → Ty Unit → Prop
  | var {Γ : List (Ty Unit)} {x : Nat} {B : Ty Unit} : Γ[x]? = some B → Synth Γ (.var x) B
  | app {Γ : List (Ty Unit)} {f u : Expr} {A B : Ty Unit} :
      Synth Γ f (.arr A B) → Check Γ u A → Synth Γ (.app f u) B
  | ascribe {Γ : List (Ty Unit)} {e : Expr} {A : Ty Unit} :
      Check Γ e A → Synth Γ (.ascribe e A) A

-- The checking judgment `Γ ⊢ e ⇐ B`, by its three rules.
@[nolint docBlame]
inductive Check : List (Ty Unit) → Expr → Ty Unit → Prop
  | unit {Γ : List (Ty Unit)} : Check Γ .unit (.base ())
  | lam {Γ : List (Ty Unit)} {body : Expr} {A C : Ty Unit} :
      Check (A :: Γ) body C → Check Γ (.lam body) (.arr A C)
  | sub {Γ : List (Ty Unit)} {e : Expr} {A : Ty Unit} : Synth Γ e A → Check Γ e A

end

-- Inversion of synthesis: the characterization `TypingSystem.synth_iff`.
theorem synth_iff (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit) :
    Synth Γ e B ↔ match e with
      | .var x => Γ[x]? = some B
      | .unit => False
      | .lam _ => False
      | .app f u => ∃ A : Ty Unit, Synth Γ f (.arr A B) ∧ Check Γ u A
      | .ascribe e A => Check Γ e A ∧ A = B := by
  constructor
  · intro h
    cases h with
    | var hx => exact hx
    | app hf hu => exact ⟨_, hf, hu⟩
    | ascribe he => exact ⟨he, rfl⟩
  · intro h
    cases e with
    | var x => exact .var h
    | unit => exact h.elim
    | lam _ => exact h.elim
    | app f u => obtain ⟨A, hf, hu⟩ := h; exact .app hf hu
    | ascribe e A => obtain ⟨he, rfl⟩ := h; exact .ascribe he

-- Inversion of checking: the characterization `TypingSystem.check_iff`.
theorem check_iff (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit) :
    Check Γ e B ↔
      (match e, B with
        | .unit, .base () => True
        | .lam body, .arr A C => Check (A :: Γ) body C
        | _, _ => False) ∨
      ∃ A : Ty Unit, Synth Γ e A ∧ A = B := by
  constructor
  · intro h
    cases h with
    | unit => exact Or.inl trivial
    | lam hb => exact Or.inl hb
    | sub hs => exact Or.inr ⟨_, hs, rfl⟩
  · rintro (h | ⟨A, hs, rfl⟩)
    · rcases e with _ | _ | body | _ | _ <;> rcases B with ⟨⟨⟩⟩ | ⟨A, C⟩ <;>
        first | exact .unit | exact .lam h | exact h.elim
    · exact .sub hs

-- The name, underscore included, is the wanted statement's.
/-- **Bidirectional typing for unit and arrows.** Provide checking and synthesis judgments for
`Ty Unit` and the raw terms `Expr`, with exactly these simultaneous rules: variables synthesize
their context type; an ascription synthesizes its annotation when its term checks against it;
application synthesizes the codomain of a synthesized arrow whose domain its argument checks;
unit checks against the unit type; an unannotated abstraction checks against an arrow when its
body checks against the codomain in the domain-extended context; and synthesis allows checking
at a syntactically equal type. The two complete characterizations exclude all other rules,
including synthesis for unit and unannotated abstractions. Context extension uses de Bruijn
indices to implement the fresh-bound-variable convention.

Source: J. Dunfield and N. Krishnaswami, “Bidirectional Typing”, ACM Computing Surveys 54(5),
article 98, §2, Figure 1 (author version: https://arxiv.org/abs/1908.05839v2). -/
@[nolint defsWithUnderscore]
def bidirectionalTyping_unitAndArrows : TypingSystem where
  check := Check
  synth := Synth
  synth_iff := synth_iff
  check_iff := check_iff

end Cslib.Languages.LambdaCalculus.Stlc.Bidirectional
