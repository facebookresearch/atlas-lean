/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.References.Syntax
public import Mathlib.Data.Nat.Notation

/-!
# The calculus F-omega with type intervals

The calculus $F^\omega_{\cdot\cdot}$ extends Girard's $F^\omega$ with top and bottom types and
replaces its kind of proper types by interval kinds $A..B$. Together with dependent arrow kinds
$(X{:}J) \to K$ these express bounded quantification, bounded type operators and singleton
kinds. This file gives the syntax and constructs the declarative system.

## Presentation

Variables are de Bruijn indices into a single context holding both term and type bindings, the
newest binding at index `0`. The binders are `Ty.all`, `Ty.lam` and `Kind.darr` (in their second
argument), and `Tm.lam` and `Tm.tlam` (in their body). `Ctx.lookup` shifts a binding found in
the context into the scope of the whole context. The side condition $X \notin \mathrm{fv}(A)$
of the $\eta$-rules is built into the de Bruijn form `.lam J (.app A.shift (.var 0))`.

`Judgments.Closed` expresses the inference rules as implications between relations. To build
the least closed bundle, `declarativeSystem` takes the intersection of all closed bundles for
the six judgments other than equality. It defines the two equalities by mutual comparison.
This works even for the application rule, which uses type equality as a premise: in each
closed bundle the two comparisons imply equality by ST-AntiSym.

## References

* [Sandro Stucki and Paolo G. Giarrusso, *A Theory of Higher-Order Subtyping with Type
  Intervals* (arXiv:2107.01883v1, Sections 2 and 3, Fig. 1 for syntax and Figs. 3 and 4 for
  the rules)][stucki2021intervals] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.FOmegaInt

mutual

/-- Types of $F^\omega_{\cdot\cdot}$: variables, $\top$, $\bot$, function types $A \to B$,
universal types $\forall X{:}K.\,A$, operator abstractions $\lambda X{:}K.\,A$ and operator
applications $A\,B$. `all K A` and `lam K A` bind index `0` in `A`. -/
inductive Ty : Type where
  /-- A type variable, as a de Bruijn index. -/
  | var : ℕ → Ty
  /-- The top type $\top$. -/
  | top : Ty
  /-- The bottom type $\bot$. -/
  | bot : Ty
  /-- The function type $A \to B$. -/
  | arr : Ty → Ty → Ty
  /-- The universal type $\forall X{:}K.\,A$. -/
  | all : Kind → Ty → Ty
  /-- The operator abstraction $\lambda X{:}K.\,A$. -/
  | lam : Kind → Ty → Ty
  /-- The operator application $A\,B$. -/
  | app : Ty → Ty → Ty

/-- Kinds of $F^\omega_{\cdot\cdot}$: interval kinds $A..B$ and dependent arrow kinds
$(X{:}J) \to K$; `darr J K` binds index `0` in `K`. -/
inductive Kind : Type where
  /-- The interval kind $A..B$ of the proper types between $A$ and $B$. -/
  | intv : Ty → Ty → Kind
  /-- The dependent arrow kind $(X{:}J) \to K$. -/
  | darr : Kind → Kind → Kind

end

mutual

/-- Rename the free variables of a type by a renaming $\rho : \mathbb{N} \to \mathbb{N}$: each
free index $n$ becomes $\rho(n)$, and under the binders of $\forall X{:}K.\,A$ and
$\lambda X{:}K.\,A$ the body $A$ is renamed by the lift of $\rho$, which sends $0$ to $0$ and
$n + 1$ to $\rho(n) + 1$. -/
def Ty.rename (ρ : ℕ → ℕ) : Ty → Ty
  | .var n => .var (ρ n)
  | .top => .top
  | .bot => .bot
  | .arr A B => .arr (A.rename ρ) (B.rename ρ)
  | .all K A => .all (K.rename ρ) (A.rename (References.Term.liftRen ρ))
  | .lam K A => .lam (K.rename ρ) (A.rename (References.Term.liftRen ρ))
  | .app A B => .app (A.rename ρ) (B.rename ρ)

/-- Rename the free variables of a kind by a renaming $\rho : \mathbb{N} \to \mathbb{N}$: both
bounds of an interval kind $A..B$ are renamed by $\rho$, and in a dependent arrow kind
$(X{:}J) \to K$ the domain $J$ is renamed by $\rho$ and $K$ by the lift of $\rho$, which sends
$0$ to $0$ and $n + 1$ to $\rho(n) + 1$. -/
def Kind.rename (ρ : ℕ → ℕ) : Kind → Kind
  | .intv A B => .intv (A.rename ρ) (B.rename ρ)
  | .darr J K => .darr (J.rename ρ) (K.rename (References.Term.liftRen ρ))

end

/-- Weaken a type by one binding: $A$ with every free index $n$ replaced by $n + 1$, the renaming
of $A$ by $n \mapsto n + 1$. -/
def Ty.shift (A : Ty) : Ty := A.rename Nat.succ

/-- Weaken a kind by one binding: $K$ with every free index $n$ replaced by $n + 1$, the renaming
of $K$ by $n \mapsto n + 1$. -/
def Kind.shift (K : Kind) : Kind := K.rename Nat.succ

/-- Lift a substitution $\sigma$ of types for indices under one binder: the lift keeps index $0$ and
sends $n + 1$ to $\sigma(n)$ weakened by one binding. -/
def liftSub (σ : ℕ → Ty) : ℕ → Ty
  | 0 => .var 0
  | n + 1 => (σ n).shift

mutual

/-- Capture-avoiding simultaneous substitution in a type: each free index $n$ becomes the type
$\sigma(n)$, and under the binders of $\forall X{:}K.\,A$ and $\lambda X{:}K.\,A$ the body $A$ is
substituted by the lift of $\sigma$, which keeps index $0$ and sends $n + 1$ to $\sigma(n)$
weakened by one binding. -/
def Ty.subst (σ : ℕ → Ty) : Ty → Ty
  | .var n => σ n
  | .top => .top
  | .bot => .bot
  | .arr A B => .arr (A.subst σ) (B.subst σ)
  | .all K A => .all (K.subst σ) (A.subst (liftSub σ))
  | .lam K A => .lam (K.subst σ) (A.subst (liftSub σ))
  | .app A B => .app (A.subst σ) (B.subst σ)

/-- Capture-avoiding simultaneous substitution in a kind: both bounds of an interval kind $A..B$
are substituted by $\sigma$, and in a dependent arrow kind $(X{:}J) \to K$ the domain $J$ is
substituted by $\sigma$ and $K$ by the lift of $\sigma$. -/
def Kind.subst (σ : ℕ → Ty) : Kind → Kind
  | .intv A B => .intv (A.subst σ) (B.subst σ)
  | .darr J K => .darr (J.subst σ) (K.subst (liftSub σ))

end

/-- The substitution of `B` for index `0`, lowering the other indices. -/
def single (B : Ty) : ℕ → Ty
  | 0 => B
  | n + 1 => .var n

/-- $A[X := B]$ for the variable `0` bound around `A`. -/
def Ty.instantiate (A B : Ty) : Ty := A.subst (single B)

/-- $K[X := B]$ for the variable `0` bound around `K`. -/
def Kind.instantiate (K : Kind) (B : Ty) : Kind := K.subst (single B)

/-- The kind $* = \bot..\top$ of all proper types. -/
def Kind.star : Kind := .intv .bot .top

/-- The non-dependent arrow kind $J \to K$, the arrow kind $(X{:}J) \to K$ with `X` not free
in `K`. -/
def Kind.arrow (J K : Kind) : Kind := .darr J K.shift

/-- Terms of $F^\omega_{\cdot\cdot}$: variables, abstractions $\lambda x{:}A.\,t$, applications
$s\,t$, type abstractions $\lambda X{:}K.\,t$ and type applications $t\,A$. `lam A t` and
`tlam K t` bind index `0` in `t`. -/
inductive Tm : Type where
  /-- A term variable, as a de Bruijn index. -/
  | var : ℕ → Tm
  /-- The abstraction $\lambda x{:}A.\,t$. -/
  | lam : Ty → Tm → Tm
  /-- The application $s\,t$. -/
  | app : Tm → Tm → Tm
  /-- The type abstraction $\lambda X{:}K.\,t$. -/
  | tlam : Kind → Tm → Tm
  /-- The type application $t\,A$. -/
  | tapp : Tm → Ty → Tm

/-- A context binding: a term variable of a type, $x{:}A$, or a type variable of a kind,
$X{:}K$. -/
inductive Binding : Type where
  /-- A term variable binding $x{:}A$. -/
  | tp : Ty → Binding
  /-- A type variable binding $X{:}K$. -/
  | kd : Kind → Binding

/-- Weaken a binding by one binding: $x{:}A$ becomes $x{:}A'$ and $X{:}K$ becomes $X{:}K'$, where
$A'$ and $K'$ are $A$ and $K$ with every free index $n$ replaced by $n + 1$. -/
def Binding.shift : Binding → Binding
  | .tp A => .tp A.shift
  | .kd K => .kd K.shift

/-- Typing contexts $\Gamma ::= \emptyset \mid \Gamma, x{:}A \mid \Gamma, X{:}K$, newest binding
first. -/
abbrev Ctx : Type := List Binding

/-- The binding of index `n` in `Γ`, moved into the scope of all of `Γ`. -/
def Ctx.lookup : Ctx → ℕ → Option Binding
  | [], _ => none
  | b :: _, 0 => some b.shift
  | _ :: Γ, n + 1 => (Ctx.lookup Γ n).map Binding.shift

/-- The judgment forms of the declarative system of $F^\omega_{\cdot\cdot}$, as relations: context
formation $\Gamma\ \mathsf{ctx}$, kind formation $\Gamma \vdash K\ \mathsf{kd}$, kinding
$\Gamma \vdash A : K$, subkinding $\Gamma \vdash J \le K$, kinded subtyping
$\Gamma \vdash A \le B : K$, kind equality $\Gamma \vdash J = K$, type equality
$\Gamma \vdash A = B : K$ and typing $\Gamma \vdash t : A$. -/
structure Judgments where
  /-- Context formation $\Gamma\ \mathsf{ctx}$. -/
  ctxWf : Ctx → Prop
  /-- Kind formation $\Gamma \vdash K\ \mathsf{kd}$. -/
  kindWf : Ctx → Kind → Prop
  /-- Kinding $\Gamma \vdash A : K$. -/
  hasKind : Ctx → Ty → Kind → Prop
  /-- Subkinding $\Gamma \vdash J \le K$. -/
  isSubkind : Ctx → Kind → Kind → Prop
  /-- Kinded subtyping $\Gamma \vdash A \le B : K$. -/
  isSubtype : Ctx → Ty → Ty → Kind → Prop
  /-- Kind equality $\Gamma \vdash J = K$. -/
  kindEq : Ctx → Kind → Kind → Prop
  /-- Type equality $\Gamma \vdash A = B : K$. -/
  typeEq : Ctx → Ty → Ty → Kind → Prop
  /-- Typing $\Gamma \vdash t : A$. -/
  hasType : Ctx → Tm → Ty → Prop

namespace Judgments

/-- Closure of a bundle of judgments under the inference rules of the declarative system of
$F^\omega_{\cdot\cdot}$ (Figs. 3 and 4 of the source), one field per rule. -/
structure Closed (S : Judgments) : Prop where
  /-- C-Empty. -/
  c_empty : S.ctxWf []
  /-- C-TmBind (binding a type variable $X{:}K$). -/
  c_kd {Γ : Ctx} {K : Kind} : S.ctxWf Γ → S.kindWf Γ K → S.ctxWf (.kd K :: Γ)
  /-- C-TpBind (binding a term variable $x{:}A$). -/
  c_tp {Γ : Ctx} {A : Ty} : S.ctxWf Γ → S.hasKind Γ A .star → S.ctxWf (.tp A :: Γ)
  /-- Wf-Intv. -/
  wf_intv {Γ : Ctx} {A B : Ty} :
    S.hasKind Γ A .star → S.hasKind Γ B .star → S.kindWf Γ (.intv A B)
  /-- Wf-DArr. -/
  wf_darr {Γ : Ctx} {J K : Kind} :
    S.kindWf Γ J → S.kindWf (.kd J :: Γ) K → S.kindWf Γ (.darr J K)
  /-- K-Var. -/
  k_var {Γ : Ctx} {X : ℕ} {K : Kind} :
    S.ctxWf Γ → Γ.lookup X = some (.kd K) → S.hasKind Γ (.var X) K
  /-- K-Top. -/
  k_top {Γ : Ctx} : S.ctxWf Γ → S.hasKind Γ .top .star
  /-- K-Bot. -/
  k_bot {Γ : Ctx} : S.ctxWf Γ → S.hasKind Γ .bot .star
  /-- K-Arr. -/
  k_arr {Γ : Ctx} {A B : Ty} :
    S.hasKind Γ A .star → S.hasKind Γ B .star → S.hasKind Γ (.arr A B) .star
  /-- K-All. -/
  k_all {Γ : Ctx} {K : Kind} {A : Ty} :
    S.kindWf Γ K → S.hasKind (.kd K :: Γ) A .star → S.hasKind Γ (.all K A) .star
  /-- K-Abs. -/
  k_abs {Γ : Ctx} {J K : Kind} {A : Ty} :
    S.kindWf Γ J → S.hasKind (.kd J :: Γ) A K → S.hasKind Γ (.lam J A) (.darr J K)
  /-- K-App. -/
  k_app {Γ : Ctx} {J K : Kind} {A B : Ty} :
    S.hasKind Γ A (.darr J K) → S.hasKind Γ B J → S.hasKind Γ (.app A B) (K.instantiate B)
  /-- K-Sing: $\Gamma \vdash A : B..C$ narrows to $\Gamma \vdash A : A..A$. -/
  k_sing {Γ : Ctx} {A B C : Ty} : S.hasKind Γ A (.intv B C) → S.hasKind Γ A (.intv A A)
  /-- K-Sub. -/
  k_sub {Γ : Ctx} {A : Ty} {J K : Kind} :
    S.hasKind Γ A J → S.isSubkind Γ J K → S.hasKind Γ A K
  /-- SK-Intv: contravariant in the lower and covariant in the upper bound. -/
  sk_intv {Γ : Ctx} {A₁ A₂ B₁ B₂ : Ty} :
    S.isSubtype Γ A₂ A₁ .star → S.isSubtype Γ B₁ B₂ .star →
      S.isSubkind Γ (.intv A₁ B₁) (.intv A₂ B₂)
  /-- SK-DArr: contravariant in the domain and covariant in the codomain. -/
  sk_darr {Γ : Ctx} {J₁ J₂ K₁ K₂ : Kind} :
    S.kindWf Γ (.darr J₁ K₁) → S.isSubkind Γ J₂ J₁ → S.isSubkind (.kd J₂ :: Γ) K₁ K₂ →
      S.isSubkind Γ (.darr J₁ K₁) (.darr J₂ K₂)
  /-- ST-Refl. -/
  st_refl {Γ : Ctx} {A : Ty} {K : Kind} : S.hasKind Γ A K → S.isSubtype Γ A A K
  /-- ST-Trans. -/
  st_trans {Γ : Ctx} {A B C : Ty} {K : Kind} :
    S.isSubtype Γ A B K → S.isSubtype Γ B C K → S.isSubtype Γ A C K
  /-- ST-Top. -/
  st_top {Γ : Ctx} {A B C : Ty} : S.hasKind Γ A (.intv B C) → S.isSubtype Γ A .top .star
  /-- ST-Bot. -/
  st_bot {Γ : Ctx} {A B C : Ty} : S.hasKind Γ A (.intv B C) → S.isSubtype Γ .bot A .star
  /-- ST-$\beta_1$. -/
  st_beta₁ {Γ : Ctx} {J K : Kind} {A B : Ty} :
    S.hasKind (.kd J :: Γ) A K → S.hasKind Γ B J →
      S.isSubtype Γ (.app (.lam J A) B) (A.instantiate B) (K.instantiate B)
  /-- ST-$\beta_2$. -/
  st_beta₂ {Γ : Ctx} {J K : Kind} {A B : Ty} :
    S.hasKind (.kd J :: Γ) A K → S.hasKind Γ B J →
      S.isSubtype Γ (A.instantiate B) (.app (.lam J A) B) (K.instantiate B)
  /-- ST-$\eta_1$. -/
  st_eta₁ {Γ : Ctx} {J K : Kind} {A : Ty} :
    S.hasKind Γ A (.darr J K) →
      S.isSubtype Γ (.lam J (.app A.shift (.var 0))) A (.darr J K)
  /-- ST-$\eta_2$. -/
  st_eta₂ {Γ : Ctx} {J K : Kind} {A : Ty} :
    S.hasKind Γ A (.darr J K) →
      S.isSubtype Γ A (.lam J (.app A.shift (.var 0))) (.darr J K)
  /-- ST-Arr: contravariant in the domain and covariant in the codomain. -/
  st_arr {Γ : Ctx} {A₁ A₂ B₁ B₂ : Ty} :
    S.isSubtype Γ A₂ A₁ .star → S.isSubtype Γ B₁ B₂ .star →
      S.isSubtype Γ (.arr A₁ B₁) (.arr A₂ B₂) .star
  /-- ST-All: contravariant in the kind of the bound variable, covariant in the body. -/
  st_all {Γ : Ctx} {K₁ K₂ : Kind} {A₁ A₂ : Ty} :
    S.hasKind Γ (.all K₁ A₁) .star → S.isSubkind Γ K₂ K₁ →
      S.isSubtype (.kd K₂ :: Γ) A₁ A₂ .star →
        S.isSubtype Γ (.all K₁ A₁) (.all K₂ A₂) .star
  /-- ST-Abs: pointwise subtyping of operators at a common kind. -/
  st_abs {Γ : Ctx} {J J₁ J₂ K : Kind} {A₁ A₂ : Ty} :
    S.hasKind Γ (.lam J₁ A₁) (.darr J K) → S.hasKind Γ (.lam J₂ A₂) (.darr J K) →
      S.isSubtype (.kd J :: Γ) A₁ A₂ K →
        S.isSubtype Γ (.lam J₁ A₁) (.lam J₂ A₂) (.darr J K)
  /-- ST-App: congruence for application with equal arguments. -/
  st_app {Γ : Ctx} {J K : Kind} {A₁ A₂ B₁ B₂ : Ty} :
    S.isSubtype Γ A₁ A₂ (.darr J K) → S.typeEq Γ B₁ B₂ J →
      S.isSubtype Γ (.app A₁ B₁) (.app A₂ B₂) (K.instantiate B₁)
  /-- ST-Bnd$_1$ (bound projection, lower bound). -/
  st_bnd₁ {Γ : Ctx} {A B₁ B₂ : Ty} : S.hasKind Γ A (.intv B₁ B₂) → S.isSubtype Γ B₁ A .star
  /-- ST-Bnd$_2$ (bound projection, upper bound). -/
  st_bnd₂ {Γ : Ctx} {A B₁ B₂ : Ty} : S.hasKind Γ A (.intv B₁ B₂) → S.isSubtype Γ A B₂ .star
  /-- ST-Intv (interval introduction). -/
  st_intv {Γ : Ctx} {A₁ A₂ B C : Ty} :
    S.isSubtype Γ A₁ A₂ (.intv B C) → S.isSubtype Γ A₁ A₂ (.intv A₁ A₂)
  /-- ST-Sub (subsumption along subkinding). -/
  st_sub {Γ : Ctx} {A₁ A₂ : Ty} {J K : Kind} :
    S.isSubtype Γ A₁ A₂ J → S.isSubkind Γ J K → S.isSubtype Γ A₁ A₂ K
  /-- SK-AntiSym, the rule of kind equality. -/
  sk_antiSym {Γ : Ctx} {J K : Kind} :
    S.isSubkind Γ J K → S.isSubkind Γ K J → S.kindEq Γ J K
  /-- ST-AntiSym, the rule of type equality. -/
  st_antiSym {Γ : Ctx} {A B : Ty} {K : Kind} :
    S.isSubtype Γ A B K → S.isSubtype Γ B A K → S.typeEq Γ A B K
  /-- T-Var. -/
  t_var {Γ : Ctx} {x : ℕ} {A : Ty} :
    S.ctxWf Γ → Γ.lookup x = some (.tp A) → S.hasType Γ (.var x) A
  /-- T-Abs. -/
  t_abs {Γ : Ctx} {A B : Ty} {t : Tm} :
    S.hasKind Γ A .star → S.hasKind Γ B .star → S.hasType (.tp A :: Γ) t B.shift →
      S.hasType Γ (.lam A t) (.arr A B)
  /-- T-App. -/
  t_app {Γ : Ctx} {A B : Ty} {s t : Tm} :
    S.hasType Γ s (.arr A B) → S.hasType Γ t A → S.hasType Γ (.app s t) B
  /-- T-TAbs. -/
  t_tabs {Γ : Ctx} {K : Kind} {A : Ty} {t : Tm} :
    S.kindWf Γ K → S.hasType (.kd K :: Γ) t A → S.hasType Γ (.tlam K t) (.all K A)
  /-- T-TApp. -/
  t_tapp {Γ : Ctx} {K : Kind} {A B : Ty} {t : Tm} :
    S.hasType Γ t (.all K A) → S.hasKind Γ B K → S.hasType Γ (.tapp t B) (A.instantiate B)
  /-- T-Sub. -/
  t_sub {Γ : Ctx} {A B : Ty} {t : Tm} :
    S.hasType Γ t A → S.isSubtype Γ A B .star → S.hasType Γ t B

/-- Inclusion of bundles of judgments, relation by relation. -/
def Le (S T : Judgments) : Prop :=
  (∀ Γ, S.ctxWf Γ → T.ctxWf Γ) ∧
  (∀ Γ K, S.kindWf Γ K → T.kindWf Γ K) ∧
  (∀ Γ A K, S.hasKind Γ A K → T.hasKind Γ A K) ∧
  (∀ Γ J K, S.isSubkind Γ J K → T.isSubkind Γ J K) ∧
  (∀ Γ A B K, S.isSubtype Γ A B K → T.isSubtype Γ A B K) ∧
  (∀ Γ J K, S.kindEq Γ J K → T.kindEq Γ J K) ∧
  (∀ Γ A B K, S.typeEq Γ A B K → T.typeEq Γ A B K) ∧
  (∀ Γ t A, S.hasType Γ t A → T.hasType Γ t A)

/-- `S` is the declarative system of $F^\omega_{\cdot\cdot}$: the least bundle of judgments
closed under the rules of Figs. 3 and 4, so that each of its relations holds exactly on the
derivable judgments. -/
structure IsDeclarativeSystem (S : Judgments) : Prop where
  /-- Every rule of the declarative system is valid in `S`. -/
  closed : S.Closed
  /-- `S` holds only on derivable judgments: it is contained in every closed bundle. -/
  least : ∀ T : Judgments, T.Closed → S.Le T

end Judgments

/-- **The declarative system of $F^\omega_{\cdot\cdot}$.** The declarative system of the
calculus $F^\omega_{\cdot\cdot}$ of Stucki and Giarrusso, over the syntax above (terms, types
with $\top$ and $\bot$, interval and dependent arrow kinds, contexts): the mutually defined
judgments of context formation, kind formation, kinding, subkinding, kinded subtyping, kind and
type equality and typing, as the least bundle of relations closed under the rules of Figs. 3
and 4 (`Judgments.Closed`), so that each relation holds exactly on the derivable judgments.
Moreover:

* kind and type equality are each the conjunction of two subkinding, respectively subtyping,
  judgments (rules SK-AntiSym and ST-AntiSym);
* the subtyping problem, which asks given $\Gamma$, $A$, $B$ and $K$ whether
  $\Gamma \vdash A \le B : K$ is derivable, is the membership problem of the relation
  `isSubtype` of the system, which by leastness holds exactly on the derivable judgments;
* the interval kind $A..B$ is inhabited by exactly the proper types between $A$ and $B$:
  $\Gamma \vdash C : A..B$ if and only if $\Gamma \vdash C : *$,
  $\Gamma \vdash A \le C : *$ and $\Gamma \vdash C \le B : *$, where $* = \bot..\top$.

The rules used here omit the gray validity premises of Figs. 3 and 4 (not read; unverified).

Source: [S. Stucki and P. G. Giarrusso, *A Theory of Higher-Order Subtyping with Type
Intervals* (arXiv:2107.01883v1, Sections 2 and 3, in particular Section 3.1 for interval
kinds, Fig. 1 and Figs. 3 and 4)][stucki2021intervals] (not read; unverified). -/
def declarativeSystem :
    {S : Judgments //
      S.IsDeclarativeSystem ∧
      (∀ Γ J K, S.kindEq Γ J K ↔ S.isSubkind Γ J K ∧ S.isSubkind Γ K J) ∧
      (∀ Γ A B K, S.typeEq Γ A B K ↔ S.isSubtype Γ A B K ∧ S.isSubtype Γ B A K) ∧
      (∀ Γ A B C, S.hasKind Γ C (.intv A B) ↔
        S.hasKind Γ C .star ∧ S.isSubtype Γ A C .star ∧ S.isSubtype Γ C B .star)} := by
  let subkind (Γ : Ctx) (J K : Kind) := ∀ T : Judgments, T.Closed → T.isSubkind Γ J K
  let subtype (Γ : Ctx) (A B : Ty) (K : Kind) := ∀ T : Judgments, T.Closed → T.isSubtype Γ A B K
  let S : Judgments := {
    ctxWf := fun Γ => ∀ T : Judgments, T.Closed → T.ctxWf Γ
    kindWf := fun Γ K => ∀ T : Judgments, T.Closed → T.kindWf Γ K
    hasKind := fun Γ A K => ∀ T : Judgments, T.Closed → T.hasKind Γ A K
    isSubkind := subkind
    isSubtype := subtype
    kindEq := fun Γ J K => subkind Γ J K ∧ subkind Γ K J
    typeEq := fun Γ A B K => subtype Γ A B K ∧ subtype Γ B A K
    hasType := fun Γ t A => ∀ T : Judgments, T.Closed → T.hasType Γ t A }
  -- For each rule, interpret its premises and apply that rule in the same closed bundle T.
  have closed : S.Closed := {
    c_empty := fun _ h => h.c_empty
    c_kd := fun g k T h => h.c_kd (g T h) (k T h)
    c_tp := fun g a T h => h.c_tp (g T h) (a T h)
    wf_intv := fun a b T h => h.wf_intv (a T h) (b T h)
    wf_darr := fun j k T h => h.wf_darr (j T h) (k T h)
    k_var := fun g e T h => h.k_var (g T h) e
    k_top := fun g T h => h.k_top (g T h)
    k_bot := fun g T h => h.k_bot (g T h)
    k_arr := fun a b T h => h.k_arr (a T h) (b T h)
    k_all := fun k a T h => h.k_all (k T h) (a T h)
    k_abs := fun j a T h => h.k_abs (j T h) (a T h)
    k_app := fun a b T h => h.k_app (a T h) (b T h)
    k_sing := fun a T h => h.k_sing (a T h)
    k_sub := fun a jk T h => h.k_sub (a T h) (jk T h)
    sk_intv := fun a b T h => h.sk_intv (a T h) (b T h)
    sk_darr := fun k j k' T h => h.sk_darr (k T h) (j T h) (k' T h)
    st_refl := fun a T h => h.st_refl (a T h)
    st_trans := fun ab bc T h => h.st_trans (ab T h) (bc T h)
    st_top := fun a T h => h.st_top (a T h)
    st_bot := fun a T h => h.st_bot (a T h)
    st_beta₁ := fun a b T h => h.st_beta₁ (a T h) (b T h)
    st_beta₂ := fun a b T h => h.st_beta₂ (a T h) (b T h)
    st_eta₁ := fun a T h => h.st_eta₁ (a T h)
    st_eta₂ := fun a T h => h.st_eta₂ (a T h)
    st_arr := fun a b T h => h.st_arr (a T h) (b T h)
    st_all := fun a k ab T h => h.st_all (a T h) (k T h) (ab T h)
    st_abs := fun a b ab T h => h.st_abs (a T h) (b T h) (ab T h)
    st_app := fun a e T h => h.st_app (a T h) (h.st_antiSym (e.1 T h) (e.2 T h))
    st_bnd₁ := fun a T h => h.st_bnd₁ (a T h)
    st_bnd₂ := fun a T h => h.st_bnd₂ (a T h)
    st_intv := fun ab T h => h.st_intv (ab T h)
    st_sub := fun ab jk T h => h.st_sub (ab T h) (jk T h)
    sk_antiSym := fun jk kj => ⟨jk, kj⟩
    st_antiSym := fun ab ba => ⟨ab, ba⟩
    t_var := fun g e T h => h.t_var (g T h) e
    t_abs := fun a b t T h => h.t_abs (a T h) (b T h) (t T h)
    t_app := fun s t T h => h.t_app (s T h) (t T h)
    t_tabs := fun k t T h => h.t_tabs (k T h) (t T h)
    t_tapp := fun t b T h => h.t_tapp (t T h) (b T h)
    t_sub := fun t ab T h => h.t_sub (t T h) (ab T h) }
  have least (T : Judgments) (h : T.Closed) : S.Le T :=
    ⟨fun _ g => g T h, fun _ _ k => k T h, fun _ _ _ a => a T h, fun _ _ _ jk => jk T h,
      fun _ _ _ _ ab => ab T h, fun _ _ _ e => h.sk_antiSym (e.1 T h) (e.2 T h),
      fun _ _ _ _ e => h.st_antiSym (e.1 T h) (e.2 T h), fun _ _ _ t => t T h⟩
  refine ⟨S, ⟨closed, least⟩, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_⟩
  -- In both directions, narrow C to C..C before widening it to the target interval.
  intro Γ A B C
  constructor
  · intro c
    exact ⟨closed.k_sub (closed.k_sing c) (closed.sk_intv (closed.st_bot c) (closed.st_top c)),
      closed.st_bnd₁ c, closed.st_bnd₂ c⟩
  · rintro ⟨c, ac, cb⟩
    exact closed.k_sub (closed.k_sing c) (closed.sk_intv ac cb)

end Cslib.Languages.LambdaCalculus.FOmegaInt
