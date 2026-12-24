/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.StrongMonad

/-!
# The computational metalanguage and its interpretation

The computational metalanguage has types built from base types by `1`, binary products and a
type constructor `T`, and terms built from variables, the unit `*`, pairs, projections, function
symbols of a signature, `[e]_T` and `let_T`. Its equational theory adds three rules for `T` to
many-sorted equational logic and the rules for `1` and products. An interpretation in a category
with finite products and a strong monad sends types to objects, contexts to products and terms in
context to morphisms.

## Main definitions

* `Cslib.Languages.ComputationalMetalanguage.computationalMetalanguage`: the equational theory of
  the metalanguage over a signature, the interpretation of its terms in context as morphisms, and
  the relation of an equation holding in an interpretation.

## Implementation notes

Terms are intrinsically typed with de Bruijn variables, so the side conditions on bound variables
in rules (ass) and (T.β) become weakening (`Term.rename`) and substitution (`Term.substOne`).
-/

@[expose] public section

namespace Cslib.Languages.ComputationalMetalanguage

open CategoryTheory Limits

universe u w v' u'

-- The types of the metalanguage over a type `B` of base types: the base types, `1`, binary
-- products and `T τ`.
inductive Ty (B : Type u) : Type u
  | base : B → Ty B
  | one : Ty B
  | prod : Ty B → Ty B → Ty B
  | T : Ty B → Ty B

-- A signature: its base types and, for types `τ₁` and `τ₂`, its function symbols `f : τ₁ → τ₂`.
structure Signature where
  Base : Type u
  Fun : Ty Base → Ty Base → Type w

-- The variables of type `τ` in a context `Γ`, as de Bruijn indices: `zero` is the last declared
-- variable.
inductive Var {B : Type u} : List (Ty B) → Ty B → Type u
  | zero {Γ : List (Ty B)} {τ : Ty B} : Var (τ :: Γ) τ
  | succ {Γ : List (Ty B)} {σ τ : Ty B} : Var Γ τ → Var (σ :: Γ) τ

-- The terms `e` with `Γ ⊢ e : τ`: variables, `*`, pairs, projections, function symbols,
-- `[e]_T` (`ret`) and `let_T x ⇐ e₁ in e₂` (`letT`), whose body `e₂` binds the variable `zero`.
inductive Term (S : Signature.{u, w}) : List (Ty S.Base) → Ty S.Base → Type (max u w)
  | var {Γ : List (Ty S.Base)} {τ : Ty S.Base} : Var Γ τ → Term S Γ τ
  | star {Γ : List (Ty S.Base)} : Term S Γ .one
  | pair {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} :
      Term S Γ τ₁ → Term S Γ τ₂ → Term S Γ (.prod τ₁ τ₂)
  | fst {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} : Term S Γ (.prod τ₁ τ₂) → Term S Γ τ₁
  | snd {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} : Term S Γ (.prod τ₁ τ₂) → Term S Γ τ₂
  | app {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} : S.Fun τ₁ τ₂ → Term S Γ τ₁ → Term S Γ τ₂
  | ret {Γ : List (Ty S.Base)} {τ : Ty S.Base} : Term S Γ τ → Term S Γ (.T τ)
  | letT {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} :
      Term S Γ (.T τ₁) → Term S (τ₁ :: Γ) (.T τ₂) → Term S Γ (.T τ₂)

namespace Term

variable {S : Signature.{u, w}}

-- A renaming of variables, extended under one more bound variable.
def liftRen {Γ Δ : List (Ty S.Base)} {σ : Ty S.Base} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ) :
    ∀ {τ}, Var (σ :: Γ) τ → Var (σ :: Δ) τ
  | _, .zero => .zero
  | _, .succ v => .succ (ρ v)

-- The renaming of the variables of a term.
def rename {Γ Δ : List (Ty S.Base)} (ρ : ∀ {τ}, Var Γ τ → Var Δ τ) :
    ∀ {τ}, Term S Γ τ → Term S Δ τ
  | _, .var v => .var (ρ v)
  | _, .star => .star
  | _, .pair a b => .pair (rename ρ a) (rename ρ b)
  | _, .fst a => .fst (rename ρ a)
  | _, .snd a => .snd (rename ρ a)
  | _, .app f a => .app f (rename ρ a)
  | _, .ret a => .ret (rename ρ a)
  | _, .letT a b => .letT (rename ρ a) (rename (liftRen ρ) b)

-- A substitution of terms for variables, extended under one more bound variable.
def liftSubst {Γ Δ : List (Ty S.Base)} {σ : Ty S.Base} (s : ∀ {τ}, Var Γ τ → Term S Δ τ) :
    ∀ {τ}, Var (σ :: Γ) τ → Term S (σ :: Δ) τ
  | _, .zero => .var .zero
  | _, .succ v => rename .succ (s v)

-- The simultaneous substitution of terms for the variables of a term.
def subst {Γ Δ : List (Ty S.Base)} (s : ∀ {τ}, Var Γ τ → Term S Δ τ) :
    ∀ {τ}, Term S Γ τ → Term S Δ τ
  | _, .var v => s v
  | _, .star => .star
  | _, .pair a b => .pair (subst s a) (subst s b)
  | _, .fst a => .fst (subst s a)
  | _, .snd a => .snd (subst s a)
  | _, .app f a => .app f (subst s a)
  | _, .ret a => .ret (subst s a)
  | _, .letT a b => .letT (subst s a) (subst (liftSubst s) b)

-- The substitution of a term for the last declared variable, the other variables kept.
def substVar {Γ : List (Ty S.Base)} {σ : Ty S.Base} (a : Term S Γ σ) :
    ∀ {τ}, Var (σ :: Γ) τ → Term S Γ τ
  | _, .zero => a
  | _, .succ v => .var v

-- `b[a/x]`, for the last declared variable `x` of the context of `b`.
def substOne {Γ : List (Ty S.Base)} {σ τ : Ty S.Base} (b : Term S (σ :: Γ) τ)
    (a : Term S Γ σ) : Term S Γ τ :=
  subst (substVar a) b

-- The equational theory of the metalanguage: `Eqv e₁ e₂` when `Γ ⊢ e₁ = e₂ : τ` is derivable.
inductive Eqv : ∀ {Γ : List (Ty S.Base)} {τ : Ty S.Base}, Term S Γ τ → Term S Γ τ → Prop
  | refl {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e : Term S Γ τ) : Eqv e e
  | symm {Γ : List (Ty S.Base)} {τ : Ty S.Base} {e₁ e₂ : Term S Γ τ} : Eqv e₁ e₂ → Eqv e₂ e₁
  | trans {Γ : List (Ty S.Base)} {τ : Ty S.Base} {e₁ e₂ e₃ : Term S Γ τ} :
      Eqv e₁ e₂ → Eqv e₂ e₃ → Eqv e₁ e₃
  | subst {Γ Δ : List (Ty S.Base)} {τ : Ty S.Base} {e₁ e₂ : Term S Γ τ}
      {s s' : ∀ {σ}, Var Γ σ → Term S Δ σ} :
      Eqv e₁ e₂ → (∀ {σ} (v : Var Γ σ), Eqv (s v) (s' v)) → Eqv (e₁.subst s) (e₂.subst s')
  | fst {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} {e₁ e₂ : Term S Γ (.prod τ₁ τ₂)} :
      Eqv e₁ e₂ → Eqv (.fst e₁) (.fst e₂)
  | snd {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} {e₁ e₂ : Term S Γ (.prod τ₁ τ₂)} :
      Eqv e₁ e₂ → Eqv (.snd e₁) (.snd e₂)
  | app {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (f : S.Fun τ₁ τ₂) {e₁ e₂ : Term S Γ τ₁} :
      Eqv e₁ e₂ → Eqv (.app f e₁) (.app f e₂)
  | one_eta {Γ : List (Ty S.Base)} (e : Term S Γ .one) : Eqv e .star
  | fst_pair {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (e₁ : Term S Γ τ₁) (e₂ : Term S Γ τ₂) :
      Eqv (.fst (.pair e₁ e₂)) e₁
  | snd_pair {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (e₁ : Term S Γ τ₁) (e₂ : Term S Γ τ₂) :
      Eqv (.snd (.pair e₁ e₂)) e₂
  | pair_eta {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (e : Term S Γ (.prod τ₁ τ₂)) :
      Eqv (.pair (.fst e) (.snd e)) e
  | pair {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} {e₁ e₁' : Term S Γ τ₁}
      {e₂ e₂' : Term S Γ τ₂} : Eqv e₁ e₁' → Eqv e₂ e₂' → Eqv (.pair e₁ e₂) (.pair e₁' e₂')
  | ret {Γ : List (Ty S.Base)} {τ : Ty S.Base} {e e' : Term S Γ τ} :
      Eqv e e' → Eqv (.ret e) (.ret e')
  | letT {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} {e₁ e₁' : Term S Γ (.T τ₁)}
      {e₂ e₂' : Term S (τ₁ :: Γ) (.T τ₂)} :
      Eqv e₁ e₁' → Eqv e₂ e₂' → Eqv (.letT e₁ e₂) (.letT e₁' e₂')
  | ass {Γ : List (Ty S.Base)} {τ₁ τ₂ τ₃ : Ty S.Base} (e₁ : Term S Γ (.T τ₁))
      (e₂ : Term S (τ₁ :: Γ) (.T τ₂)) (e₃ : Term S (τ₂ :: Γ) (.T τ₃)) :
      Eqv (.letT (.letT e₁ e₂) e₃)
        (.letT e₁ (.letT e₂ (e₃.rename (liftRen fun {_} v => .succ v))))
  | T_beta {Γ : List (Ty S.Base)} {τ₁ τ₂ : Ty S.Base} (e₁ : Term S Γ τ₁)
      (e₂ : Term S (τ₁ :: Γ) (.T τ₂)) : Eqv (.letT (.ret e₁) e₂) (e₂.substOne e₁)
  | T_eta {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e : Term S Γ (.T τ)) :
      Eqv (.letT e (.ret (.var .zero))) e

end Term

variable {C : Type u'} [Category.{v'} C] [HasTerminal C] [HasBinaryProducts C]

-- The interpretation of the types, for a monad on `C` and objects for the base types: `1` is the
-- terminal object, `τ₁ × τ₂` the product and `T τ` the monad applied to `⟦τ⟧`.
noncomputable def Ty.interp {B : Type u} (M : Monad C) (b : B → C) : Ty B → C
  | .base x => b x
  | .one => ⊤_ C
  | .prod τ₁ τ₂ => Ty.interp M b τ₁ ⨯ Ty.interp M b τ₂
  | .T τ => M.obj (Ty.interp M b τ)

-- An interpretation of the metalanguage over a signature `S` in `C`: a strong monad
-- `(T, η, μ, t)` on `C`, objects for the base types and morphisms for the function symbols.
structure Interpretation (S : Signature.{u, w}) (C : Type u') [Category.{v'} C] [HasTerminal C]
    [HasBinaryProducts C] where
  monad : Monad C
  strength : ∀ A B : C, A ⨯ monad.obj B ⟶ monad.obj (A ⨯ B)
  isStrongMonad : (IsStrongMonad C).1 monad strength
  base : S.Base → C
  fn : ∀ {τ₁ τ₂ : Ty S.Base}, S.Fun τ₁ τ₂ → (Ty.interp monad base τ₁ ⟶ Ty.interp monad base τ₂)

namespace Interpretation

variable {S : Signature.{u, w}} (I : Interpretation S C)

-- The interpretation of a type.
noncomputable abbrev ty (τ : Ty S.Base) : C := Ty.interp I.monad I.base τ

-- The interpretation of a context: the terminal object for the empty context, and `⟦Γ⟧ ⨯ ⟦τ⟧`
-- for `Γ, x : τ`.
noncomputable def ctx : List (Ty S.Base) → C
  | [] => ⊤_ C
  | τ :: Γ => ctx Γ ⨯ I.ty τ

-- The interpretation of a variable: its projection.
noncomputable def var : ∀ {Γ : List (Ty S.Base)} {τ : Ty S.Base}, Var Γ τ → (I.ctx Γ ⟶ I.ty τ)
  | _ :: _, _, .zero => prod.snd
  | _ :: _, _, .succ v => prod.fst ≫ var v

-- The interpretation of a term in context: a morphism from the interpretation of the context to
-- that of the type. For `g : A ⟶ T B`, the extension `g*` is `T g ≫ μ_B`.
noncomputable def term : ∀ {Γ : List (Ty S.Base)} {τ : Ty S.Base}, Term S Γ τ → (I.ctx Γ ⟶ I.ty τ)
  | _, _, .var v => I.var v
  | _, _, .star => terminal.from _
  | _, _, .pair a b => prod.lift (term a) (term b)
  | _, _, .fst a => term a ≫ prod.fst
  | _, _, .snd a => term a ≫ prod.snd
  | _, _, .app f a => term a ≫ I.fn f
  | _, _, .ret a => term a ≫ I.monad.η.app _
  | _, _, .letT a b =>
      prod.lift (𝟙 _) (term a) ≫ I.strength _ _ ≫ I.monad.map (term b) ≫ I.monad.μ.app _

-- An equation holds in the interpretation when both sides denote the same morphism.
def Holds {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ) : Prop :=
  I.term e₁ = I.term e₂

end Interpretation

-- The parts of the metalanguage over a signature `S`, with its interpretations in `C`: an
-- equational theory, an interpretation of terms in context and a relation of an equation holding
-- in an interpretation.
structure Metalanguage (S : Signature.{u, w}) (C : Type u') [Category.{v'} C]
    [HasTerminal C] [HasBinaryProducts C] where
  eqv : ∀ {Γ : List (Ty S.Base)} {τ : Ty S.Base}, Term S Γ τ → Term S Γ τ → Prop
  term : ∀ (I : Interpretation S C) {Γ : List (Ty S.Base)} {τ : Ty S.Base},
    Term S Γ τ → (I.ctx Γ ⟶ I.ty τ)
  holds : ∀ (_ : Interpretation S C) {Γ : List (Ty S.Base)} {τ : Ty S.Base},
    Term S Γ τ → Term S Γ τ → Prop

/-- **The computational metalanguage and its interpretation.** The *metalanguage* has types
$\tau ::= A \mid 1 \mid \tau_1 \times \tau_2 \mid T\tau$ over base types $A$, and terms built from
variables, $*$, pairs, projections, function symbols of a signature, $[e]_T : T\tau$ for
$e : \tau$, and $\Gamma \vdash (\mathrm{let}_T\ x \Leftarrow e_1\ \mathrm{in}\ e_2) : T\tau_2$
for $\Gamma \vdash e_1 : T\tau_1$ and $\Gamma, x : \tau_1 \vdash e_2 : T\tau_2$. Its equational
theory has the rules of many-sorted equational logic, the η-rule for $1$, the β- and η-rules for
$\times$, congruence for pairing, $[-]_T$ and $\mathrm{let}_T$, and

- (ass) $\mathrm{let}_T\ x_2 \Leftarrow (\mathrm{let}_T\ x_1 \Leftarrow e_1\ \mathrm{in}\ e_2)
  \ \mathrm{in}\ e_3 = \mathrm{let}_T\ x_1 \Leftarrow e_1\ \mathrm{in}
  \ (\mathrm{let}_T\ x_2 \Leftarrow e_2\ \mathrm{in}\ e_3)$, in a context $\Gamma$ with
  $\Gamma \vdash e_1 : T\tau_1$, $\Gamma, x_1 : \tau_1 \vdash e_2 : T\tau_2$ and
  $\Gamma, x_2 : \tau_2 \vdash e_3 : T\tau_3$, the bound variables $x_1, x_2$ being distinct and
  not declared in $\Gamma$ (so $x_1$ is not free in $e_3$);
- (T.β) $\mathrm{let}_T\ x \Leftarrow [e_1]_T\ \mathrm{in}\ e_2 = e_2[e_1/x]$ for
  $\Gamma \vdash e_1 : \tau_1$ and $\Gamma, x : \tau_1 \vdash e_2 : T\tau_2$; (T.η)
  $\mathrm{let}_T\ x \Leftarrow e\ \mathrm{in}\ [x]_T = e$ for $\Gamma \vdash e : T\tau$.

An *interpretation* in a category with finite products and a strong monad $(T, \eta, \mu, t)$
sends types to objects ($T\tau$ to $T[\![\tau]\!]$), contexts to products, and a term in context
$\Gamma$ to a morphism from $[\![\Gamma]\!]$, with $[\![\, [e]_T ]\!] = [\![e]\!] ; \eta$ and
$[\![\mathrm{let}_T\ x \Leftarrow e_1\ \mathrm{in}\ e_2]\!] = \langle \mathrm{id}, [\![e_1]\!]
\rangle ; t ; [\![e_2]\!]^*$; an equation holds when both sides denote the same morphism.

Here the types are `Ty`, the terms in context over a signature `S` (its base types and function
symbols) are `Term S Γ τ`, and the equational theory is `Term.Eqv`. An interpretation
(`Interpretation S C`) is a strong monad on a category `C` with a terminal object and binary
products, together with objects for the base types and morphisms for the function symbols; it
interprets types by `Ty.interp`, contexts by `Interpretation.ctx`, variables by
`Interpretation.var` and terms by `Interpretation.term`, and an equation holds when the two sides
have the same interpretation (`Interpretation.Holds`). For $g : A \to TB$, $g^*$ is
$Tg ; \mu_B$. This definition collects the equational theory (`Term.Eqv`), the interpretation of
terms (`Interpretation.term`) and the relation of an equation holding (`Interpretation.Holds`), as
the fields `eqv`, `term` and `holds` of a `Metalanguage`; its type states that `eqv` is the
equational theory, that `term` is the interpretation of terms, and that an equation holds in an
interpretation exactly when its two sides have the same interpretation.

Source: [E. Moggi, *Notions of computation and monads* (Section 3.1, Definition 3.7 with
Tables 8, 9 and 10) (not read; unverified)][moggi1991notions]. -/
noncomputable def computationalMetalanguage (S : Signature.{u, w}) (C : Type u')
    [Category.{v'} C] [HasTerminal C] [HasBinaryProducts C] :
    { M : Metalanguage S C //
      (∀ {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ),
        M.eqv e₁ e₂ ↔ Term.Eqv e₁ e₂) ∧
      (∀ (I : Interpretation S C) {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e : Term S Γ τ),
        M.term I e = I.term e) ∧
      ∀ (I : Interpretation S C) {Γ : List (Ty S.Base)} {τ : Ty S.Base} (e₁ e₂ : Term S Γ τ),
        M.holds I e₁ e₂ ↔ M.term I e₁ = M.term I e₂ } :=
  ⟨⟨Term.Eqv, fun I => I.term, fun I => I.Holds⟩, fun _ _ => Iff.rfl, fun _ {_} {_} _ => rfl,
    fun _ {_} {_} _ _ => Iff.rfl⟩

-- The docstring of `computationalMetalanguage` describes these declarations.
attribute [nolint docBlame] Ty Signature Signature.Base Signature.Fun Var Term Term.liftRen
  Term.rename Term.liftSubst Term.subst Term.substVar Term.substOne Term.Eqv Ty.interp
  Interpretation Interpretation.monad Interpretation.strength Interpretation.isStrongMonad
  Interpretation.base Interpretation.fn Interpretation.ty Interpretation.ctx Interpretation.var
  Interpretation.term Interpretation.Holds Metalanguage Metalanguage.eqv Metalanguage.term
  Metalanguage.holds

end Cslib.Languages.ComputationalMetalanguage
