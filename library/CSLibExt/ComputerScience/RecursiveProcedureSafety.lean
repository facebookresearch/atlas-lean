/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Equivalence

/-!
# Inductive safety certificates for recursive procedures

Procedure names double as fresh predicate symbols. Keeping calls separate from the base
language lets us substitute summaries without extending the interpretation of that language.
-/

@[expose] public section

namespace Cslib.RecursiveProcedure

open FirstOrder

variable {n : ℕ}

/-- A quantifier-free procedure body with free variables in `α`. Conjunction and disjunction
combine arbitrary quantifier-free tests over the signature `S` with positive calls. Thus
negations may occur inside tests but never on calls, as in negation normal form. A call to
procedure `q` takes exactly `arity q` terms over `S`. -/
inductive Body (S : Language) (arity : Fin n → ℕ) (α : Type*) where
  | test (φ : S.Formula α) (h : φ.IsQF)
  | call (q : Fin n) (args : Fin (arity q) → S.Term α)
  | conj (left right : Body S arity α)
  | disj (left right : Body S arity α)

variable {S : Language} {arity : Fin n → ℕ}

/-- In a body over `S` with variables in `α`, simultaneously replace each call by the callee's
summary from `π`, an `S`-formula on its interface, substituting the argument terms for the free
interface variables. Bound variables of summaries are untouched; base tests, conjunctions and
disjunctions are preserved. -/
def Body.expand {α : Type*} (π : (q : Fin n) → S.Formula (Fin (arity q))) :
    Body S arity α → S.Formula α
  | .test φ _ => φ
  | .call q args => (π q).subst args
  | .conj a b => a.expand π ⊓ b.expand π
  | .disj a b => a.expand π ⊔ b.expand π

/-- **Inductive safety certificate for recursive procedure summaries.** Fix a first-order
signature `S`, a theory `T` over it and `n` procedures with a distinguished `main`. Procedure
`p` has `arity p` interface variables and `locals p` local variables, indexed separately so
all are distinct. Its quantifier-free body `β p` uses only these variables. Each procedure
has its own fresh predicate, used only positively in bodies and applied to as many `S`-terms
as it has interface variables.

The environment `π` assigns each procedure an `S`-formula on its interface. Expand each body
by simultaneously substituting the callees' summaries at the given arguments, avoiding capture.
Then `π` certifies an `S`-formula `ψ` on the main interface exactly when, in every nonempty
model of `T`:

* for every main interface assignment, the main summary implies `ψ`;
* for each procedure and every assignment to its interface and locals, its expanded body
  implies its summary on the same interface.

An empty tuple contributes no quantifiers.

Source: [A. Komuravelli, A. Gurfinkel, and S. Chaki, *SMT-based Model Checking for Recursive
Programs* (CAV 2014, arXiv:1405.4028v2, Section 3, p. 7,
definition of a safety proof)][komuravelli2014smtv2] (not read; unverified). -/
def IsSafetyCertificate (T : S.Theory) (main : Fin n) (arity locals : Fin n → ℕ)
    (β : (p : Fin n) → Body S arity (Fin (arity p) ⊕ Fin (locals p)))
    (ψ : S.Formula (Fin (arity main))) (π : (p : Fin n) → S.Formula (Fin (arity p))) : Prop :=
  (π main ⟹[T] ψ) ∧ ∀ p, (β p).expand π ⟹[T] (π p).relabel Sum.inl

end Cslib.RecursiveProcedure
