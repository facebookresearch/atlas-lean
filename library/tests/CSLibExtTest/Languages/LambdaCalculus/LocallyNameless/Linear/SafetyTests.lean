/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Linear.Safety

/-!
# Tests for call-by-value safety and the affine variant of the linear λ-calculus

Statement pins restate every public declaration of `Linear.Safety` (each theorem with exactly the
instance assumptions of its declaration, and each rule of `Value`, `Step` and `AffineTyping`), so
an added hypothesis or a drifted statement fails here; dropping an instance assumption from a
declaration need not.

Boundary tests:
* affine typing accepts `λx. ⟨⟩ : A ⊸ 1`, and linear typing rejects it (with inexhaustible
  names);
* the notes' example `λx. λy. x : A ⊸ B ⊸ A` is affine and, with inexhaustible names, not
  linear;
* each kind of redex takes its step;
* an open tensor elimination with distinct resources `x`, `y` in the two pair components and `z`
  in the body puts the second component first and keeps `z`, and the public preservation theorem
  types the result in an ambient context ordered differently from the premises;
* call by value does not substitute an argument that is not a value, and reduces the function of
  an application before its argument;
* an additive pair of non-values is a value and does not step; a variable is not a value;
* the closed term `⟨⟩ ⟨⟩` is a normal form that is not a value, and it has no type;
* the structural safety schema's substitution rule fails for linear typing.
-/

@[expose] public section

universe u v

namespace Cslib.LambdaCalculus.LocallyNameless.Linear.SafetyTests

open Cslib.LambdaCalculus.LocallyNameless
open Linear Term Ty Context

/-! ### Statement pins: values and steps -/

section RulePins

variable {Var : Type u} {t t' s s' u w v : Term Var}

example (h : (Term.abs t).LC) : Value (.abs t) := .abs h
example (hv : Value v) (hw : Value w) : Value (.pair v w) := .pair hv hw
example : Value (.unit : Term Var) := .unit
example (h : (Term.lpair t s).LC) : Value (.lpair t s) := .lpair h
example (hv : Value v) : Value (.inl v) := .inl hv
example (hv : Value v) : Value (.inr v) := .inr hv
example : Value (.lunit : Term Var) := .lunit

example (h : (Term.abs t).LC) (hv : Value v) : Step (.app (.abs t) v) (t ^ v) := .beta h hv
example (h : Step t t') : Step (.app t s) (.app t' s) := .appL h
example (hv : Value v) (h : Step s s') : Step (.app v s) (.app v s') := .appR hv h
example (h : Step t t') : Step (.pair t s) (.pair t' s) := .pairL h
example (hv : Value v) (h : Step s s') : Step (.pair v s) (.pair v s') := .pairR hv h
example (h : Step t t') : Step (.casePair t u) (.casePair t' u) := .casePair h
example (hv : Value v) (hw : Value w) : Step (.casePair (.pair v w) u) (u.open₂ v w) :=
  .casePairPair hv hw
example (h : Step t t') : Step (.caseUnit t u) (.caseUnit t' u) := .caseUnit h
example : Step (.caseUnit .unit u) u := .caseUnitUnit
example (h : Step t t') : Step (.proj₁ t) (.proj₁ t') := .proj₁ h
example : Step (.proj₁ (.lpair t s)) t := .proj₁Pair
example (h : Step t t') : Step (.proj₂ t) (.proj₂ t') := .proj₂ h
example : Step (.proj₂ (.lpair t s)) s := .proj₂Pair
example (h : Step t t') : Step (.inl t) (.inl t') := .inl h
example (h : Step t t') : Step (.inr t) (.inr t') := .inr h
example (h : Step t t') : Step (.casePlus t u w) (.casePlus t' u w) := .casePlus h
example (hv : Value v) : Step (.casePlus (.inl v) u w) (u ^ v) := .casePlusInl hv
example (hv : Value v) : Step (.casePlus (.inr v) u w) (w ^ v) := .casePlusInr hv
example (h : Step t t') : Step (.caseZero t) (.caseZero t') := .caseZero h

end RulePins

/-! ### Statement pins: theorems -/

section TheoremPins

variable {Var : Type u} {Base : Type v}

example {v t' : Term Var} (hv : Value v) : ¬ Step v t' := hv.not_step

example [HasFresh Var] {Γ : Context Var (Ty Base)} {t t' : Term Var} {A : Ty Base}
    (hs : Step t t') (ht : Γ ⊢ t ∶ A) : Γ ⊢ t' ∶ A :=
  hs.preservation ht

example {t : Term Var} {A : Ty Base} (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) :
    Value t ∨ ∃ t', Step t t' :=
  Step.progress ht

example [HasFresh Var] {t t' : Term Var} {A : Ty Base}
    (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) (hs : Relation.ReflTransGen Step t t') :
    Value t' ∨ ∃ t'', Step t' t'' :=
  ht.value_or_step_of_reflTransGen hs

example [HasFresh Var] {t t' : Term Var} {A : Ty Base}
    (ht : ([] : Context Var (Ty Base)) ⊢ t ∶ A) (hs : Relation.ReflTransGen Step t t') :
    ¬ (¬ Value t' ∧ Relation.Normal Step t') :=
  ht.not_stuck_of_reflTransGen hs

example {Γ : Context Var (Ty Base)} {t : Term Var} {A : Ty Base} (h : Γ ⊢ t ∶ A) :
    AffineTyping Γ t A :=
  h.affine

end TheoremPins

/-! ### Statement pins: affine rules -/

section AffinePins

variable {Var : Type u} {Base : Type v} {Γ Γ₁ Γ₂ Δ : Context Var (Ty Base)}
  {A B C : Ty Base} {t s u w : Term Var}

example {x : Var} : AffineTyping [⟨x, A⟩] (fvar x) A := .var
example (L : Finset Var) (h : ∀ x ∉ L, AffineTyping (⟨x, A⟩ :: Γ) (t ^ fvar x) B) :
    AffineTyping Γ (.abs t) (lolli A B) := .abs L h
example (hs : Γ.Split Γ₁ Γ₂) (h₁ : AffineTyping Γ₁ t (lolli A B)) (h₂ : AffineTyping Γ₂ s A) :
    AffineTyping Γ (.app t s) B := .app hs h₁ h₂
example (hs : Γ.Split Γ₁ Γ₂) (h₁ : AffineTyping Γ₁ t A) (h₂ : AffineTyping Γ₂ s B) :
    AffineTyping Γ (.pair t s) (tensor A B) := .pair hs h₁ h₂
example (L : Finset Var) (hs : Γ.Split Γ₁ Δ) (h₁ : AffineTyping Γ₁ t (tensor A B))
    (h₂ : ∀ x ∉ L, ∀ y ∉ L, x ≠ y →
      AffineTyping (⟨y, B⟩ :: ⟨x, A⟩ :: Δ) (u.open₂ (fvar x) (fvar y)) C) :
    AffineTyping Γ (.casePair t u) C := .casePair L hs h₁ h₂
example : AffineTyping ([] : Context Var (Ty Base)) .unit one := .unit
example (hs : Γ.Split Γ₁ Δ) (h₁ : AffineTyping Γ₁ t one) (h₂ : AffineTyping Δ u C) :
    AffineTyping Γ (.caseUnit t u) C := .caseUnit hs h₁ h₂
example (h₁ : AffineTyping Γ t A) (h₂ : AffineTyping Γ s B) :
    AffineTyping Γ (.lpair t s) (.with A B) := .lpair h₁ h₂
example (h : AffineTyping Γ t (.with A B)) : AffineTyping Γ (.proj₁ t) A := .proj₁ h
example (h : AffineTyping Γ t (.with A B)) : AffineTyping Γ (.proj₂ t) B := .proj₂ h
example (h : AffineTyping Γ t A) : AffineTyping Γ (.inl t) (oplus A B) := .inl h
example (h : AffineTyping Γ t B) : AffineTyping Γ (.inr t) (oplus A B) := .inr h
example (L : Finset Var) (hs : Γ.Split Γ₁ Δ) (h₁ : AffineTyping Γ₁ t (oplus A B))
    (h₂ : ∀ x ∉ L, AffineTyping (⟨x, A⟩ :: Δ) (u ^ fvar x) C)
    (h₃ : ∀ y ∉ L, AffineTyping (⟨y, B⟩ :: Δ) (w ^ fvar y) C) :
    AffineTyping Γ (.casePlus t u w) C := .casePlus L hs h₁ h₂ h₃
example (h : Γ✓) : AffineTyping Γ .lunit top := .lunit h
example (hs : Γ.Split Γ₁ Δ) (h : AffineTyping Γ₁ t zero) : AffineTyping Γ (.caseZero t) C :=
  .caseZero hs h
example (hs : Γ.Split Γ₁ Δ) (h : AffineTyping Γ₁ t A) : AffineTyping Γ t A := .weaken hs h

end AffinePins

/-! ### Boundary tests -/

section Boundary

variable {Var : Type u} {Base : Type v}

/-- `λx. x`. -/
private abbrev idTm : Term Var := .abs (.bvar 0)

private theorem idTm_lc : (idTm : Term Var).LC := LC.abs ∅ fun x _ => by exact LC.fvar x

/-- Affine typing accepts `λx. ⟨⟩ : A ⊸ 1`. -/
example (A : Ty Base) : AffineTyping ([] : Context Var (Ty Base)) (.abs .unit) (lolli A one) :=
  .abs ∅ fun x _ => .weaken (Γ₁ := []) (Δ := [⟨x, A⟩])
    ⟨List.nodupKeys_singleton _, List.Perm.refl _⟩ .unit

/-- Linear typing rejects `λx. ⟨⟩ : A ⊸ 1`, when outside every finite set of names there is
another name. -/
example [HasFresh Var] (A : Ty Base) :
    ¬ ([] : Context Var (Ty Base)) ⊢ .abs .unit ∶ (lolli A one) := by
  intro h
  obtain ⟨_, _, _, L, hb⟩ := Typing.abs_iff.1 h
  obtain ⟨x, hx⟩ := fresh_exists L
  obtain ⟨h1, -⟩ := Typing.unit_iff.1 (hb x hx)
  cases h1

/-- The notes' example `λx. λy. x : A ⊸ B ⊸ A` is affine. -/
example (A B : Ty Base) :
    AffineTyping ([] : Context Var (Ty Base)) (.abs (.abs (.bvar 1))) (lolli A (lolli B A)) :=
  .abs ∅ fun x _ => .abs {x} fun y hy =>
    .weaken (Γ₁ := [⟨x, A⟩]) (Δ := [⟨y, B⟩])
      ⟨by
        change List.NodupKeys ([⟨y, B⟩, ⟨x, A⟩] : Context Var (Ty Base))
        simpa [List.NodupKeys, List.keys] using hy,
       List.Perm.swap _ _ _⟩ .var

/-- The notes' example `λx. λy. x : A ⊸ B ⊸ A` is not linear, when outside every finite set of
names there is another name. -/
example [HasFresh Var] (A B : Ty Base) :
    ¬ ([] : Context Var (Ty Base)) ⊢ .abs (.abs (.bvar 1)) ∶ (lolli A (lolli B A)) := by
  intro h
  obtain ⟨_, _, h₁, L, hL⟩ := Typing.abs_iff.1 h
  cases h₁
  obtain ⟨x, hx⟩ := fresh_exists L
  obtain ⟨_, _, h₂, L', hL'⟩ := Typing.abs_iff.1 (hL x hx)
  cases h₂
  obtain ⟨y, hy⟩ := fresh_exists L'
  have h₃ := Typing.var_iff.1 (hL' y hy)
  simp at h₃

/-- Each kind of redex takes its step. -/
example : Step (.app idTm .unit : Term Var) .unit := .beta idTm_lc .unit
example : Step (.casePair (.pair .unit .lunit) (.pair (.bvar 0) (.bvar 1)) : Term Var)
    (.pair .lunit .unit) := .casePairPair .unit .lunit
example : Step (.caseUnit .unit .lunit : Term Var) .lunit := .caseUnitUnit
example : Step (.proj₁ (.lpair .unit .lunit) : Term Var) .unit := .proj₁Pair
example : Step (.proj₂ (.lpair .unit .lunit) : Term Var) .lunit := .proj₂Pair
example : Step (.casePlus (.inl .unit) (.bvar 0) .lunit : Term Var) .unit := .casePlusInl .unit
example : Step (.casePlus (.inr .unit) .lunit (.bvar 0) : Term Var) .unit := .casePlusInr .unit

/-- An open tensor elimination. With `vx = ⟨x, x⟩` and `vy = ⟨y, y⟩` lazy additive pairs (values
built from distinct resources `x` and `y`), `case ⟨vx, vy⟩ of ⟨a, b⟩ => ⟨⟨b, a⟩, z⟩` steps to
`⟨⟨vy, vx⟩, z⟩`: bound index `0` is the second component and index `1` the first, and `z` is kept.
With `x : A`, `y : B` and `z : C`, preservation types the result in the ambient context
`z, x, y`, while the premises split it as `x, y` (for the pair) and `z` (for the body). -/
example [DecidableEq Var] [HasFresh Var] (x y z : Var) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (A B C : Ty Base) :
    Step (.casePair (.pair (.lpair (.fvar x) (.fvar x)) (.lpair (.fvar y) (.fvar y)))
        (.pair (.pair (.bvar 0) (.bvar 1)) (.fvar z)) : Term Var)
      (.pair (.pair (.lpair (.fvar y) (.fvar y)) (.lpair (.fvar x) (.fvar x))) (.fvar z)) ∧
    ([⟨z, C⟩, ⟨x, A⟩, ⟨y, B⟩] : Context Var (Ty Base)) ⊢
      .pair (.pair (.lpair (.fvar y) (.fvar y)) (.lpair (.fvar x) (.fvar x))) (.fvar z) ∶
      (tensor (tensor (.with B B) (.with A A)) C) := by
  have hstep : Step (.casePair (.pair (.lpair (.fvar x) (.fvar x)) (.lpair (.fvar y) (.fvar y)))
      (.pair (.pair (.bvar 0) (.bvar 1)) (.fvar z)) : Term Var)
      (.pair (.pair (.lpair (.fvar y) (.fvar y)) (.lpair (.fvar x) (.fvar x))) (.fvar z)) :=
    .casePairPair (.lpair (LC.lpair (LC.fvar x) (LC.fvar x)))
      (.lpair (LC.lpair (LC.fvar y) (LC.fvar y)))
  refine ⟨hstep, hstep.preservation ?_⟩
  have hperm : ([⟨z, C⟩, ⟨x, A⟩, ⟨y, B⟩] : Context Var (Ty Base)).Perm
      ([⟨x, A⟩, ⟨y, B⟩] ++ [⟨z, C⟩]) :=
    List.perm_append_comm (l₁ := ([⟨z, C⟩] : Context Var (Ty Base)))
      (l₂ := [⟨x, A⟩, ⟨y, B⟩])
  refine Typing.casePair (A := .with A A) (B := .with B B)
    (Γ₁ := [⟨x, A⟩, ⟨y, B⟩]) (Δ := [⟨z, C⟩]) {x, y, z} ⟨?_, hperm⟩
    (Typing.pair (Γ₁ := [⟨x, A⟩]) (Γ₂ := [⟨y, B⟩]) ⟨?_, List.Perm.refl _⟩
      (.lpair .var .var) (.lpair .var .var)) ?_
  · change List.NodupKeys ([⟨z, C⟩, ⟨x, A⟩, ⟨y, B⟩] : Context Var (Ty Base))
    simp [List.NodupKeys, List.keys, hxy, hxz.symm, hyz.symm]
  · change List.NodupKeys ([⟨x, A⟩, ⟨y, B⟩] : Context Var (Ty Base))
    simp [List.NodupKeys, List.keys, hxy]
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
    change ([⟨b, .with B B⟩, ⟨a, .with A A⟩, ⟨z, C⟩] : Context Var (Ty Base)) ⊢
      .pair (.pair (.fvar b) (.fvar a)) (.fvar z) ∶
      (tensor (tensor (.with B B) (.with A A)) C)
    refine Typing.pair (Γ₁ := [⟨b, .with B B⟩, ⟨a, .with A A⟩]) (Γ₂ := [⟨z, C⟩])
      ⟨?_, List.Perm.refl _⟩
      (Typing.pair (Γ₁ := [⟨b, .with B B⟩]) (Γ₂ := [⟨a, .with A A⟩]) ⟨?_, List.Perm.refl _⟩
        .var .var) .var
    · change List.NodupKeys ([⟨b, .with B B⟩, ⟨a, .with A A⟩, ⟨z, C⟩] :
        Context Var (Ty Base))
      simp [List.NodupKeys, List.keys, Ne.symm hab, ha.2.2, hb.2.2]
    · change List.NodupKeys ([⟨b, .with B B⟩, ⟨a, .with A A⟩] : Context Var (Ty Base))
      simp [List.NodupKeys, List.keys, Ne.symm hab]

/-- Call by value does not substitute an argument that is not a value:
`(λx. ⟨x, ⟨⟩⟩) ((λy. y) ⟨⟩)` steps only to `(λx. ⟨x, ⟨⟩⟩) ⟨⟩`. -/
example {w : Term Var}
    (h : Step (.app (.abs (.pair (.bvar 0) .unit)) (.app idTm .unit) : Term Var) w) :
    w = .app (.abs (.pair (.bvar 0) .unit)) .unit := by
  cases h with
  | beta _ hv => cases hv
  | appL h => cases h
  | appR _ h =>
    cases h with
    | beta _ _ => rfl
    | appL h => cases h
    | appR _ h => cases h

/-- Call by value reduces the function of an application before its argument. -/
example {w : Term Var} (h : Step (.app (.app idTm idTm) (.app idTm .unit) : Term Var) w) :
    w = .app idTm (.app idTm .unit) := by
  cases h with
  | appL h =>
    cases h with
    | beta _ _ => rfl
    | appL h => cases h
    | appR _ h => cases h
  | appR hv _ => cases hv

/-- An additive pair is lazy: it is a value even when its components are not, and it does not
step. -/
example : Value (.lpair (.app idTm .unit) (.app idTm .lunit) : Term Var) :=
  .lpair (LC.lpair (LC.app idTm_lc LC.unit) (LC.app idTm_lc LC.lunit))

example {w : Term Var} (h : Step (.lpair (.app idTm .unit) .unit : Term Var) w) : False := by
  cases h

/-- A variable is not a value. -/
example (x : Var) : ¬ Value (fvar x : Term Var) := by
  intro h
  cases h

/-- The closed term `⟨⟩ ⟨⟩` is a normal form that is not a value, and it has no type. -/
example : Relation.Normal Step (.app .unit .unit : Term Var) := by
  rintro ⟨w, h⟩
  cases h with
  | appL h => cases h
  | appR _ h => cases h

example : ¬ Value (.app .unit .unit : Term Var) := by
  intro h
  cases h

example (A : Ty Base) : ¬ ([] : Context Var (Ty Base)) ⊢ .app .unit .unit ∶ A := by
  intro h
  obtain ⟨_, _, _, _, h₁, _⟩ := Typing.app_iff.1 h
  obtain ⟨_, h₂⟩ := Typing.unit_iff.1 h₁
  cases h₂

/-- The structural safety schema's substitution rule fails for linear typing: with
`Γ = [y : A]`, the term `⟨x, y⟩` has type `A ⊗ A` in `x : A, Γ` and `y` has type `A` in `Γ`, but
`⟨y, y⟩`, the result of substituting `y` for `x`, does not have type `A ⊗ A` in `Γ`. -/
example [DecidableEq Var] (x y : Var) (hxy : x ≠ y) (A : Ty Base) :
    ((⟨x, A⟩ :: [⟨y, A⟩] : Context Var (Ty Base)) ⊢ .pair (.fvar x) (.fvar y) ∶ (tensor A A)) ∧
    (([⟨y, A⟩] : Context Var (Ty Base)) ⊢ .fvar y ∶ A) ∧
    ¬ (([⟨y, A⟩] : Context Var (Ty Base)) ⊢ (Term.pair (.fvar x) (.fvar y)).subst x (.fvar y) ∶
      (tensor A A)) := by
  refine ⟨Typing.pair (Γ₁ := [⟨x, A⟩]) (Γ₂ := [⟨y, A⟩]) ⟨?_, List.Perm.refl _⟩ Typing.var
    Typing.var, Typing.var, ?_⟩
  · change List.NodupKeys (⟨x, A⟩ :: [⟨y, A⟩] : Context Var (Ty Base))
    simp [List.NodupKeys, List.keys, hxy]
  · intro h
    simp only [Term.subst, hxy, ↓reduceIte] at h
    obtain ⟨_, _, Γ₁, Γ₂, _, hsp, h₁, h₂⟩ := Typing.pair_iff.1 h
    rw [Typing.var_iff] at h₁ h₂
    subst h₁ h₂
    have := hsp.perm.length_eq
    simp at this

end Boundary

end Cslib.LambdaCalculus.LocallyNameless.Linear.SafetyTests
