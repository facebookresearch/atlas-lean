/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ZFAxioms
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Relativization and transitive models of set theory

* `relativizeSetTheory` bounds the quantifiers of a set-theory formula by a guard with one
  distinguished variable. The guard and the original formula use the same free-variable context;
  disjoint sets of free variables can be embedded into a sum before applying the operation.
* `realizeRelativization` evaluates the resulting formula in the ambient membership structure on
  `ZFSet`. The original variables and guard parameters have disjoint slots.
* `RelativizationDomain` represents either a set or a class given by a formula and a finite tuple
  of parameters. `RelativizationDomain.members` is its class of members,
  `RelativizationDomain.Holds` evaluates a relativized formula at an assignment, and
  `RelativizationDomain.Satisfies` evaluates every formula in a family at that assignment.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

/- Mathlib's primitive quantifier is universal. `relabel` places the distinguished argument
at the current bound-variable level, keeping the guard's own binders beyond that level. -/
def relativizeSetTheory {α : Type*} (guard : Language.graph.Formula (α ⊕ Unit)) :
    ∀ {n}, Language.graph.BoundedFormula α n → Language.graph.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal s t
  | _, .rel r ts => .rel r ts
  | _, .imp φ ψ => (relativizeSetTheory guard φ).imp (relativizeSetTheory guard ψ)
  | n, .all φ =>
    let boundGuard := BoundedFormula.relabel
      (Sum.elim Sum.inl (fun _ ↦ Sum.inr (Fin.last n))) guard
    (boundGuard.imp (relativizeSetTheory guard φ)).all

local instance zfSetGraphStructure : Language.graph.Structure ZFSet where
  RelMap | .adj => fun xs ↦ xs 0 ∈ xs 1

def realizeRelativization {α β : Type*} (guard : Language.graph.Formula (β ⊕ Unit))
    (φ : Language.graph.Formula α) (v : α → ZFSet) (params : β → ZFSet) : Prop :=
  Formula.Realize
    (relativizeSetTheory (guard.relabel (Sum.map Sum.inr id)) (φ.relabel Sum.inl))
    (Sum.elim v params)

inductive RelativizationDomain where
  | set (w : ZFSet)
  | definableClass {n : ℕ} (guard : Language.graph.Formula (Fin n ⊕ Unit)) (params : Fin n → ZFSet)

namespace RelativizationDomain

def members : RelativizationDomain → Set ZFSet
  | .set w => w.toSet
  | .definableClass guard params => {x | guard.Realize (Sum.elim params (fun _ ↦ x))}

def Holds {α : Type*} (W : RelativizationDomain) (φ : Language.graph.Formula α)
    (v : α → ZFSet) : Prop :=
  match W with
  | .set w =>
    let guard : Language.graph.Formula (Unit ⊕ Unit) :=
      Language.adj.formula₂ (.var (.inr ())) (.var (.inl ()))
    realizeRelativization guard φ v (fun _ ↦ w)
  | .definableClass guard params => realizeRelativization guard φ v params

def Satisfies {α : Type*} (W : RelativizationDomain) (Φ : Set (Language.graph.Formula α))
    (v : α → ZFSet) : Prop :=
  ∀ φ ∈ Φ, W.Holds φ v

/-- **Relativization and transitive models of set theory.** Let `W` be a `ZFSet` or a class defined
by a first-order formula with an assignment to its finitely many parameter slots. The language is
that of `ZFTheory`: logical equality and one binary relation interpreted as membership in `ZFSet`.
The relativization to `W` keeps atomic formulas and propositional connectives and restricts each
quantifier to members of `W`. `W` satisfies a formula at an assignment if its relativization is
true in the ambient membership structure at that assignment; it satisfies a family of formulas
if it satisfies every member. A transitive model of a theory `T` (by default ZF) has at least one
member, contains every member of each of its members, and satisfies every sentence in `T`. For
infinite `T` the last condition ranges over sentences in the metatheory, not over conjuncts of a
single sentence of set theory.

Source: [Peter Koepke, *Models of Set Theory I* (§2, Definition 1 and discussion) (not read;
unverified)][koepke2013models]. -/
def IsTransitiveModel (W : RelativizationDomain) (T : Language.graph.Theory := ZFTheory) : Prop :=
  W.members.Nonempty ∧
    (match W with
    | .set w => w.IsTransitive
    | .definableClass _ _ => ∀ ⦃x y : ZFSet⦄, x ∈ y → y ∈ W.members → x ∈ W.members) ∧
    W.Satisfies T Empty.elim

end RelativizationDomain

end Cslib.Logic.FOL
