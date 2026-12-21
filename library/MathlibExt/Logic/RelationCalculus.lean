/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Rel

/-!
# The calculus of relations

Terms over relation letters are built using composition, complement, union, converse, and
identity. Evaluate them in the algebra of binary relations on a carrier. An equation is valid if
it holds for every interpretation in a nonempty carrier, and finitely valid if this holds for
every finite nonempty carrier. A fragment specifies which operations may occur in the terms.

See Y. Nakamura, [*The Undecidability of FO3 and the Calculus of Relations with Just One Binary
Relation*](https://arxiv.org/abs/2610.35770v1), Section 2.
-/

@[expose] public section

namespace RelationCalculus

universe u v

/-- The operation symbols that may be allowed in a fragment of the calculus. -/
inductive Operator
  | composition
  | complement
  | union
  | converse
  | identity

/-- A term of the calculus of relations over a type `A` of relation letters. -/
inductive Term (A : Type u)
  | letter : A → Term A
  | comp : Term A → Term A → Term A
  | compl : Term A → Term A
  | union : Term A → Term A → Term A
  | converse : Term A → Term A
  | id : Term A

namespace Term

variable {A : Type u}

/-- A term belongs to the fragment with symbols `allowed` if every operation in it is allowed. -/
def UsesOnly (allowed : Set Operator) : Term A → Prop
  | .letter _ => True
  | .comp t s => .composition ∈ allowed ∧ UsesOnly allowed t ∧ UsesOnly allowed s
  | .compl t => .complement ∈ allowed ∧ UsesOnly allowed t
  | .union t s => .union ∈ allowed ∧ UsesOnly allowed t ∧ UsesOnly allowed s
  | .converse t => .converse ∈ allowed ∧ UsesOnly allowed t
  | .id => .identity ∈ allowed

/-- Interpret a term using Mathlib's binary relations on the model carrier. -/
def eval {X : Type v} (I : A → SetRel X X) : Term A → SetRel X X
  | .letter a => I a
  | .comp t s => (eval I t).comp (eval I s)
  | .compl t => (eval I t)ᶜ
  | .union t s => eval I t ∪ eval I s
  | .converse t => (eval I t).inv
  | .id => SetRel.id

end Term

/-- An equational formula of the calculus of relations. -/
structure Equation (A : Type u) where
  /-- The left-hand term. -/
  lhs : Term A
  /-- The right-hand term. -/
  rhs : Term A

namespace Equation

variable {A : Type u}

/-- Both terms of the equation use only operations from the given fragment. -/
def UsesOnly (allowed : Set Operator) (e : Equation A) : Prop :=
  e.lhs.UsesOnly allowed ∧ e.rhs.UsesOnly allowed

/-- An equation holds under an interpretation if both terms denote the same binary relation. -/
def Holds {X : Type v} (e : Equation A) (I : A → SetRel X X) : Prop := e.lhs.eval I = e.rhs.eval I

/-- An equation is valid in universe `v` if it holds in every nonempty model in that universe. -/
def Valid (e : Equation A) : Prop :=
  ∀ (X : Type v), Nonempty X → ∀ I : A → SetRel X X, e.Holds I

/-- Finite validity restricts the models to finite nonempty carriers. -/
def FinitelyValid (e : Equation A) : Prop :=
  ∀ (X : Type v), Nonempty X → Finite X → ∀ I : A → SetRel X X, e.Holds I

/-- A valid equation holds in every finite model in the same universe. -/
theorem Valid.finitelyValid {e : Equation A} (h : Valid.{u, v} e) : FinitelyValid.{u, v} e :=
  fun X hX _ I ↦ h X hX I

end Equation
end RelationCalculus
