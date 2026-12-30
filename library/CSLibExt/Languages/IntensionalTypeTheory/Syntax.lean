/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.AbstractBindingTreeSimultaneous
public import Mathlib.Data.Fin.VecNotation

/-!
# Raw syntax of intensional type theory

The object language is the fragment of the second presentation of type theory in the HoTT book
with universes, dependent functions, dependent pairs and identity types. Its raw expressions are
abstract binding trees over the signature `Former`, with free variables named by `Name`. So
expressions that differ only in the names of bound variables are equal: named syntactic forms are
`AbstractBindingTree.NamedTree Former.arity Former.binds Name`, they resolve to the same
expression exactly when they are α-equivalent (`NamedTree.alphaEquiv_iff_resolve_eq`), and for
infinitely many names every expression comes from one (`NamedTree.exists_named_resolve_eq`).

Single substitution `B[x := a]` is the capture-avoiding substitution of abstract binding trees, and
simultaneous substitution is `AbstractBindingTree.substNames`. Nothing here is about derivability:
raw contexts and judgments need not be well formed, and variables need not be declared.

The definitions take any type `Name`. For fresh variables to exist always, `Name` has to be
infinite.

## References

* [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
  Mathematics* (§§1.2–1.3; Appendix A, Preliminaries, A.2.1–A.2.5, A.2.10)][ufp2013hott].
-/

@[expose] public section

universe u

namespace Cslib.Languages.IntensionalTypeTheory

open AbstractBindingTree

/-- **Type and term formers** of the fragment with universes, dependent functions, dependent pairs
and identity types. There is one universe for each external natural number `i`.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, A.2.3–A.2.5 and A.2.10, pp. 436–439)][ufp2013hott]. -/
inductive Former where
  /-- The universe `𝒰ᵢ`. -/
  | univ (i : ℕ)
  /-- The dependent function type `∏ (x : A), B`. -/
  | pi
  /-- The abstraction `λ (x : A). b`. -/
  | lam
  /-- The application `f(a)`. -/
  | app
  /-- The dependent pair type `∑ (x : A), B`. -/
  | sigma
  /-- The pair `(a, b)`. -/
  | pair
  /-- The eliminator of the dependent pair type. -/
  | indSigma
  /-- The identity type `a =_A b`. -/
  | idType
  /-- Reflexivity `refl_a`. -/
  | refl
  /-- The eliminator of the identity type. -/
  | indId
  deriving DecidableEq

/-- **Number of arguments of each former**, with the type annotations counted: the domain `A` of
`λ (x : A). b`, the types `A` and `B` of the eliminator of `∑ (x : A), B`, and the type `A` of
`a =_A b` and of its eliminator. -/
abbrev Former.arity : Former → ℕ
  | .univ _ => 0
  | .pi | .lam | .app | .sigma | .pair => 2
  | .indSigma => 5
  | .idType => 3
  | .refl => 1
  | .indId => 6

/-- **Number of variables bound in each argument.** The second argument of `pi`, `lam` and `sigma`
binds one variable. For `indSigma` the arguments are `A`, `x. B`, `z. C`, `x. y. g` and `p`; for
`indId` they are `A`, `x. y. p. C`, `z. c`, `a`, `b` and `p'`. No other argument binds a variable.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, A.2.4, pp. 436–437, A.2.5, p. 437, and A.2.10, p. 439)][ufp2013hott]. -/
abbrev Former.binds : (o : Former) → Fin o.arity → ℕ
  | .univ _ => ![]
  | .pi | .lam | .sigma => ![0, 1]
  | .app | .pair => ![0, 0]
  | .indSigma => ![0, 1, 1, 2, 0]
  | .idType => ![0, 0, 0]
  | .refl => ![0]
  | .indId => ![0, 3, 1, 0, 0, 0]

/-- **Raw expressions**, up to the names of bound variables. They are the abstract binding trees
over the formers of the fragment that have no unbound slot: variables from `Name`, and formers
applied to arguments with the prescribed numbers of bound variables.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (§1.2, p. 23, footnote 5; Appendix A, Preliminaries, p. 429, and
A.2)][ufp2013hott]. -/
abbrev RawExpr (Name : Type u) := AbstractBindingTree Former.arity Former.binds Name 0

namespace RawExpr

variable {Name : Type u}

/-- The variable `x`. -/
def var (x : Name) : RawExpr Name := .fvar x

/-- The universe `𝒰ᵢ`, with its level `i` written out. -/
def univ (i : ℕ) : RawExpr Name := .op (.univ i) fun j => j.elim0

/-- The application `f(a)`. -/
def app (f a : RawExpr Name) : RawExpr Name := .op .app fun | 0 => f | 1 => a

/-- The pair `(a, b)`. -/
def pair (a b : RawExpr Name) : RawExpr Name := .op .pair fun | 0 => a | 1 => b

/-- The identity type `a =_A b`. -/
def idType (A a b : RawExpr Name) : RawExpr Name := .op .idType fun | 0 => A | 1 => a | 2 => b

/-- Reflexivity `refl_a`. -/
def refl (a : RawExpr Name) : RawExpr Name := .op .refl fun | 0 => a

/-- **The non-dependent function type** `A → B`: the dependent function type whose bound variable
does not occur in `B`. See `arrow_eq_pi`. -/
def arrow (A B : RawExpr Name) : RawExpr Name :=
  .op .pi fun | 0 => A | 1 => B.renameBound (Fin.natAdd 1)

/-- **The cartesian product** `A × B`: the dependent pair type whose bound variable does not occur
in `B`. See `prod_eq_sigma`. -/
def prod (A B : RawExpr Name) : RawExpr Name :=
  .op .sigma fun | 0 => A | 1 => B.renameBound (Fin.natAdd 1)

variable [DecidableEq Name]

/-- The dependent function type `∏ (x : A), B`, which binds the free occurrences of `x` in `B` but
not those in `A`. -/
def pi (x : Name) (A B : RawExpr Name) : RawExpr Name :=
  .op .pi fun | 0 => A | 1 => abstractNames (singleName x) B

/-- The abstraction `λ (x : A). b`, which includes its domain `A` and binds the free occurrences of
`x` in `b` but not those in `A`. -/
def lam (x : Name) (A b : RawExpr Name) : RawExpr Name :=
  .op .lam fun | 0 => A | 1 => abstractNames (singleName x) b

/-- The dependent pair type `∑ (x : A), B`, which binds the free occurrences of `x` in `B` but not
those in `A`. -/
def sigma (x : Name) (A B : RawExpr Name) : RawExpr Name :=
  .op .sigma fun | 0 => A | 1 => abstractNames (singleName x) B

/-- The eliminator `ind_{∑ (x : A), B}(z. C, x'. y'. g, p)` of a dependent pair type. It binds `x`
in `B`, `z` in `C`, and the two distinct variables `x' = xy 0` and `y' = xy 1` in `g`, and nothing
in `A` and `p`. The names `x` and `x'` may be the same. -/
def indSigma (x : Name) (A B : RawExpr Name) (z : Name) (C : RawExpr Name)
    (xy : Fin 2 ↪ Name) (g p : RawExpr Name) : RawExpr Name :=
  .op .indSigma fun
    | 0 => A
    | 1 => abstractNames (singleName x) B
    | 2 => abstractNames (singleName z) C
    | 3 => abstractNames xy g
    | 4 => p

/-- The eliminator `ind_{=_A}(x. y. p. C, z. c, a, b, p')` of an identity type. It binds the three
distinct variables `x = xyp 0`, `y = xyp 1` and `p = xyp 2` in `C`, and `z` in `c`, and nothing in
`A`, `a`, `b` and `p'`. -/
def indId (A : RawExpr Name) (xyp : Fin 3 ↪ Name) (C : RawExpr Name) (z : Name)
    (c a b p' : RawExpr Name) : RawExpr Name :=
  .op .indId fun
    | 0 => A
    | 1 => abstractNames xyp C
    | 2 => abstractNames (singleName z) c
    | 3 => a
    | 4 => b
    | 5 => p'

/-- **Non-dependent functions.** If `x` is not free in `B`, then `A → B` is `∏ (x : A), B`.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, A.2.4, p. 437)][ufp2013hott]. -/
theorem arrow_eq_pi {x : Name} {B : RawExpr Name} (A : RawExpr Name) (h : x ∉ B.freeVars) :
    arrow A B = pi x A B := by
  refine congrArg (op Former.pi) (funext fun i => ?_)
  match i with
  | 0 => rfl
  | 1 => exact (abstractNames_eq_renameBound fun _ => h).symm

/-- **Cartesian products.** If `x` is not free in `B`, then `A × B` is `∑ (x : A), B`.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, A.2.5, p. 437)][ufp2013hott]. -/
theorem prod_eq_sigma {x : Name} {B : RawExpr Name} (A : RawExpr Name) (h : x ∉ B.freeVars) :
    prod A B = sigma x A B := by
  refine congrArg (op Former.sigma) (funext fun i => ?_)
  match i with
  | 0 => rfl
  | 1 => exact (abstractNames_eq_renameBound fun _ => h).symm

end RawExpr

/-- **Raw contexts.** A context `x₁ : A₁, …, xₙ : Aₙ` is a finite list, possibly empty, of distinct
variables, each with an expression. The first entry of the list is `x₁ : A₁`. The expressions are
arbitrary: this is not the judgment that the context is well formed.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, Preliminaries, p. 428, and A.2.1, p. 434)][ufp2013hott]. -/
@[ext] structure RawContext (Name : Type u) where
  /-- The declarations `xₖ : Aₖ`, in order. -/
  entries : List (Name × RawExpr Name)
  /-- The declared variables are distinct. -/
  nodup : (entries.map Prod.fst).Nodup

namespace RawContext

variable {Name : Type u}

/-- The variables `x₁, …, xₙ` of a context, in order. -/
def vars (Γ : RawContext Name) : List Name := Γ.entries.map Prod.fst

/-- The empty context. -/
def empty : RawContext Name := ⟨[], .nil⟩

/-- **Juxtaposition** `Γ, Δ` of two contexts without a common variable. -/
def append (Γ Δ : RawContext Name) (h : Γ.vars.Disjoint Δ.vars) : RawContext Name :=
  ⟨Γ.entries ++ Δ.entries, by simpa using List.nodup_append'.mpr ⟨Γ.nodup, Δ.nodup, h⟩⟩

/-- **Extension** `Γ, x : A` of a context by a variable `x` that it does not contain. -/
def extend (Γ : RawContext Name) (x : Name) (A : RawExpr Name) (h : x ∉ Γ.vars) :
    RawContext Name :=
  Γ.append ⟨[(x, A)], by simp⟩ (by simpa [vars] using h)

/-- **Substitution in a context.** For `Δ = (y₁ : D₁, …, yₘ : Dₘ)`, the context `Δ[x := a]` is
`y₁ : D₁[a/x], …, yₘ : Dₘ[a/x]`. It is meant for the part `Δ` of a context `Γ, x : A, Δ` and an
expression `a` with free variables in `Γ`; then `x` and the free variables of `a` are different
from all `yⱼ`. The definition does not ask for this.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, A.2.2, p. 435)][ufp2013hott]. -/
instance instHasSubstitution [DecidableEq Name] :
    HasSubstitution (RawContext Name) Name (RawExpr Name) where
  subst Δ x a :=
    ⟨Δ.entries.map fun e => (e.1, e.2[x := a]), by simpa [Function.comp_def] using Δ.nodup⟩

/-- **Substitution keeps the variables of a context.** So `Γ, Δ[x := a]` is again a juxtaposition
of contexts without a common variable whenever `Γ, Δ` is. -/
@[simp] theorem vars_subst [DecidableEq Name] (Δ : RawContext Name) (x : Name) (a : RawExpr Name) :
    (Δ[x := a]).vars = Δ.vars := by
  simp [vars, HasSubstitution.subst, Function.comp_def]

end RawContext

/-- **Raw judgments of intensional type theory.** The object language is the fragment with
universes, dependent functions, dependent pairs and identity types.

* Its raw expressions are variables from `Name` and the formers `𝒰ᵢ` for a natural number `i`,
  `∏ (x : A), B`, `λ (x : A). b`, `f(a)`, `∑ (x : A), B`, `(a, b)`,
  `ind_{∑ (x : A), B}(z. C, x. y. g, p)`, `a =_A b`, `refl_a` and
  `ind_{=_A}(x. y. p. C, z. c, a, b, p')`, applied to raw expressions. Expressions that differ only
  in the names of bound variables are equal.
* Its raw contexts are finite lists `x₁ : A₁, …, xₙ : Aₙ` of distinct variables with raw
  expressions; the list may be empty.

A raw judgment has one of the three forms `Γ ctx`, `Γ ⊢ a : A` and `Γ ⊢ a ≡ a' : A`, for a raw
context `Γ` and raw expressions `a`, `a'` and `A`. It is a syntactic object and may or may not be
derivable. In `x₁ : A₁, …, xₙ : Aₙ ⊢ a : A` a free occurrence of `xₖ` in `Aₖ₊₁, …, Aₙ`, `a` or `A`
refers to the `k`th declaration.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, Preliminaries, pp. 428–429, and A.2, p. 433)][ufp2013hott]. -/
inductive RawJudgment (Name : Type u) where
  /-- The context `Γ` is well formed: `Γ ctx`. -/
  | ctx (Γ : RawContext Name)
  /-- The expression `a` has type `A` in the context `Γ`: `Γ ⊢ a : A`. -/
  | typing (Γ : RawContext Name) (a A : RawExpr Name)
  /-- The expressions `a` and `a'` are judgmentally equal of type `A` in `Γ`: `Γ ⊢ a ≡ a' : A`. -/
  | eq (Γ : RawContext Name) (a a' A : RawExpr Name)

end Cslib.Languages.IntensionalTypeTheory
