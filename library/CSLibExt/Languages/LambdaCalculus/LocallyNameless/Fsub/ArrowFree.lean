/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Subtype

/-!
# F-sub without function types

The subtyping fragment of system F-sub without function types keeps only the top type, type
variables and bounded universal types, and is presented by the normal-form subtyping rules, in
which transitivity is not a rule. This module defines, over the syntax, contexts and
well-formedness of CSLib's locally nameless F-sub, the types and contexts without function or sum
types, the subtyping relation of the fragment given by its four rules, and its subtyping problem.
Its rules are those of CSLib's subtyping relation `Sub` for F-sub without the function and sum
rules, with the top and variable rules also requiring a context and a type without function types.
The cofinite premise of the quantifier rule agrees with the source's rule when the type of
variables `Var` has a fresh name for every finite set (`HasFresh`).

## Main definitions

* `Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree.IsArrowFree`: types without function or
  sum types.
* `Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree.EnvIsArrowFree`: contexts of subtype bounds
  by such types.
* `Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree.SubMinus`: the subtyping relation of F-sub
  without function types.
* `Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree.subtypingProblem`: its subtyping problem.

## References

* [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
  (arXiv:1908.05294v1, Fig. 1, p. 1:3; §2, Definitions 1 and 2, p. 1:3; §3, Fig. 2 and
  Definition 4, p. 1:4; §4.3, Definition 8, p. 1:7)][hu2019dsub].
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

variable {Var : Type*}

/-- **Types without function types.** The types of F-sub without function types: the top type,
type variables (bound variables, by their index, and free variables), and bounded universal types
$\forall X <: S.\, U$ whose bound $S$ and body $U$ are again of this kind. Types are those of
CSLib's locally nameless F-sub, so bound variables are identified up to renaming; function and
sum types are excluded.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(Fig. 1, p. 1:3, for the types of F-sub; §4.3, Definition 8, p. 1:7)][hu2019dsub]. -/
inductive IsArrowFree : Ty Var → Prop
  | top : IsArrowFree top
  | bvar (n : ℕ) : IsArrowFree (bvar n)
  | fvar (X : Var) : IsArrowFree (fvar X)
  | all {σ τ : Ty Var} : IsArrowFree σ → IsArrowFree τ → IsArrowFree (all σ τ)

/-- **Contexts without function types.** A context of CSLib's F-sub is a context of F-sub
without function types when every binding in it is a subtype bound $X <: T$ by a type $T$
without function types.

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§3, Fig. 2, p. 1:4; §4.3, Definition 8, p. 1:7)][hu2019dsub]. -/
def EnvIsArrowFree (Γ : Env Var) : Prop :=
  ∀ b ∈ Γ, ∃ T, b.2 = Binding.sub T ∧ IsArrowFree T

/-- **Subtyping in F-sub without function types.** The judgment $\Gamma \vdash S <: U$ derived by
the four normal-form rules: every type without function types is a subtype of the top type
(F-Top); a variable is a subtype of itself (F-VarRefl); a variable $X$ with bound $X <: T$ in
$\Gamma$ is a subtype of every supertype of $T$ (F-Tvar'); and $\forall X <: S.\, U$ is a subtype
of $\forall X <: S'.\, U'$ when $S'$ is a subtype of $S$ and $U$, opened at a fresh variable $X$
bound by $X <: S'$, is a subtype of $U'$ opened at $X$, for all $X$ outside a finite set (F-All).
Its rules are those of CSLib's subtyping relation `Sub` for F-sub without the function and sum
rules, with the top and variable rules also requiring a context and a type without function
types. The top rule requires a well-formed context without function types and a well-formed left
type without function types, and the variable rule a well-formed context without function types
in which the variable is declared; these side conditions encode the source's convention that
contexts are well formed and types are closed with respect to their context. The cofinite premise
of F-All agrees with the source's rule when the type of variables `Var` has a fresh name for every
finite set (`HasFresh`).

Source: [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§4.3, Definition 8, p. 1:7, with §3, Fig. 2 and Definition 4, p. 1:4, and the convention and
Definitions 1 and 2 of §2, p. 1:3)][hu2019dsub]. -/
inductive SubMinus [DecidableEq Var] : Env Var → Ty Var → Ty Var → Prop
  | top {Γ : Env Var} {σ : Ty Var} :
      Γ.Wf → EnvIsArrowFree Γ → σ.Wf Γ → IsArrowFree σ → SubMinus Γ σ top
  | refl_tvar {Γ : Env Var} {X : Var} :
      Γ.Wf → EnvIsArrowFree Γ → (fvar X).Wf Γ → SubMinus Γ (fvar X) (fvar X)
  | trans_tvar {Γ : Env Var} {X : Var} {σ σ' : Ty Var} :
      Binding.sub σ ∈ Γ.dlookup X → SubMinus Γ σ σ' → SubMinus Γ (fvar X) σ'
  | all {Γ : Env Var} {σ σ' τ τ' : Ty Var} (L : Finset Var) :
      SubMinus Γ σ σ' →
      (∀ X ∉ L, SubMinus (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) →
      SubMinus Γ (all σ' τ') (all σ τ)

/-- **Subtyping problem of F-sub without function types.** The set of triples
$(\Gamma, S, U)$ of a context and two types of CSLib's F-sub for which $\Gamma \vdash S <: U$ is
derivable in F-sub without function types. The cofinite premise of the quantifier rule agrees
with the source's rule when the type of variables `Var` has a fresh name for every finite set
(`HasFresh`).

Source: as on the ATLAS roadmap page *The calculus F<: without function types*, for the subtyping
of [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments*
(§4.3, Definition 8 and Theorem 5, p. 1:7)][hu2019dsub]. -/
def subtypingProblem [DecidableEq Var] : Set (Env Var × Ty Var × Ty Var) :=
  {p | SubMinus p.1 p.2.1 p.2.2}

/-- A context is without function types exactly when every binding in it is a subtype bound by a
type without function types. -/
theorem envIsArrowFree_iff (Γ : Env Var) :
    EnvIsArrowFree Γ ↔ ∀ b ∈ Γ, ∃ T, b.2 = Binding.sub T ∧ IsArrowFree T := by
  rw [EnvIsArrowFree]

/-- A triple lies in the subtyping problem exactly when its subtyping judgment is derivable. -/
theorem mem_subtypingProblem [DecidableEq Var] (Γ : Env Var) (σ τ : Ty Var) :
    (Γ, σ, τ) ∈ subtypingProblem ↔ SubMinus Γ σ τ := by
  rw [subtypingProblem, Set.mem_ofPred_eq]

end Cslib.LambdaCalculus.LocallyNameless.Fsub.ArrowFree
