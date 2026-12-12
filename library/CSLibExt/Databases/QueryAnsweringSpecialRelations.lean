/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Semantics

/-!
# Query answering with transitive and ordered relations

This file defines open-world first-order query answering over a relational signature split into
base and distinguished relations. It gives the three semantics studied by Amarilli, Benedikt,
Bourhis and Vanden Boom: distinguished relations may be required to be transitive, to be the
transitive closures of paired base relations, or to be strict linear orders on the elements of an
instance.

An instance is a set of typed relational facts. Its carrier is required to be its active domain when
it is used as a query-answering extension. Initial facts may live on a smaller carrier; an embedding
maps them into each extension, allowing the extension to introduce new elements while preserving
the distinct initial elements.

## References

* Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, *Query Answering
  with Transitive and Linear-Ordered Data*, IJCAI 2016, Section 2,
  <https://arxiv.org/abs/1607.00813v1>.
-/

@[expose] public section

namespace Cslib.Databases.QueryAnswering

open FirstOrder
open FirstOrder.Language

universe u v

/-- A relational signature split into disjoint base and distinguished relations. Distinguished
relations are binary. -/
structure Signature (R : Type u) where
  /-- The arity of each relation. -/
  arity : R → ℕ
  /-- The base relations. -/
  base : Set R
  /-- The distinguished relations, on which special semantics will be imposed. -/
  distinguished : Set R
  /-- Every relation is either base or distinguished. -/
  covers : base ∪ distinguished = Set.univ
  /-- No relation is both base and distinguished. -/
  disjoint : Disjoint base distinguished
  /-- Every distinguished relation is binary. -/
  distinguished_binary : ∀ r ∈ distinguished, arity r = 2

namespace Signature

/-- The first-order relational language of a split signature. -/
def language {R : Type u} (S : Signature R) : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun n => {r : R // S.arity r = n}

/-- A typed relational fact over `M`: a relation and one element for each argument position. -/
abbrev Atom {R : Type u} (S : Signature R) (M : Type v) :=
  Σ r : R, Fin (S.arity r) → M

/-- A possibly finite or infinite relational instance. -/
abbrev Instance {R : Type u} (S : Signature R) (M : Type v) := Set (S.Atom M)

/-- A finite set of initial facts. -/
structure FiniteFacts {R : Type u} (S : Signature R) (M : Type v) where
  /-- The initial facts. -/
  facts : Set (S.Atom M)
  /-- The initial fact set is finite. -/
  finite_facts : facts.Finite
  /-- Every initial carrier element occurs in an initial fact. -/
  carrier_active : ∀ x : M, ∃ a ∈ facts, ∃ i, a.2 i = x

namespace Instance

variable {R : Type u} {S : Signature R} {M : Type v}

/-- The first-order structure represented by an instance. -/
@[instance_reducible]
def model (I : S.Instance M) : S.language.Structure M where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs =>
    ⟨r.1, fun i => xs (Fin.cast r.2 i)⟩ ∈ I

/-- A first-order sentence is true in an instance when it is true in the represented relational
structure. -/
def Realizes (I : S.Instance M) (φ : S.language.Sentence) : Prop :=
  @Sentence.Realize S.language M I.model φ

/-- Every sentence of a first-order theory is true in an instance. -/
def Models (I : S.Instance M) (T : S.language.Theory) : Prop :=
  ∀ φ ∈ T, I.Realizes φ

/-- The active domain of an instance: the elements occurring in at least one fact. -/
def activeDomain (I : S.Instance M) : Set M :=
  {x | ∃ a ∈ I, ∃ i, a.2 i = x}

/-- An instance uses its carrier as its active domain, as a set of facts does in database
semantics. -/
def IsActiveDomain (I : S.Instance M) : Prop :=
  I.activeDomain = Set.univ

/-- `I` extends the finite initial facts `F₀` along the embedding `e`. The embedding permits new
elements in `I` while preserving distinct initial elements. -/
def Extends {C : Type v} (I : S.Instance M) (e : C ↪ M) (F₀ : S.FiniteFacts C) : Prop :=
  ∀ a ∈ F₀.facts, ⟨a.1, e ∘ a.2⟩ ∈ I

/-- The binary relation represented by a relation symbol known to have arity two. -/
def binaryRel (I : S.Instance M) (r : R) (hr : S.arity r = 2) : M → M → Prop :=
  fun x y => ⟨r, fun i => ![x, y] (Fin.cast hr i)⟩ ∈ I

/-- Every distinguished relation of `I` is transitive (not necessarily reflexive). -/
def HasTransitiveDistinguished (I : S.Instance M) : Prop :=
  ∀ (r : R) (hr : r ∈ S.distinguished),
    IsTrans M (I.binaryRel r (S.distinguished_binary r hr))

/-- Every distinguished relation of `I` is a strict linear order on the active domain: it is
irreflexive, transitive, and compares every two distinct active elements. -/
def HasStrictLinearOrderDistinguished (I : S.Instance M) : Prop :=
  ∀ (r : R) (hr : r ∈ S.distinguished),
    let rel := I.binaryRel r (S.distinguished_binary r hr)
    (∀ x : M, ¬ rel x x) ∧ IsTrans M rel ∧
      ∀ ⦃x y : M⦄, x ∈ I.activeDomain → y ∈ I.activeDomain → x ≠ y → rel x y ∨ rel y x

end Instance

end Signature

/-- A split signature together with the base relation whose transitive closure interprets each
distinguished relation. -/
structure TransitiveClosureSignature (R : Type u) extends Signature R where
  /-- The base relation paired with each distinguished relation. -/
  baseOf : R → R
  /-- A paired relation is in the base signature. -/
  baseOf_mem : ∀ r ∈ distinguished, baseOf r ∈ base
  /-- A paired base relation is binary. -/
  baseOf_binary : ∀ r ∈ distinguished, arity (baseOf r) = 2

namespace TransitiveClosureSignature

/-- Every distinguished relation is exactly the (non-reflexive) transitive closure of its paired
base relation. -/
def HasTransitiveClosureDistinguished {R : Type u} (S : TransitiveClosureSignature R)
    {M : Type v} (I : S.toSignature.Instance M) : Prop :=
  ∀ (r : R) (hr : r ∈ S.distinguished) (x y : M),
    I.binaryRel r (S.distinguished_binary r hr) x y ↔
      Relation.TransGen
        (I.binaryRel (S.baseOf r) (S.baseOf_binary r hr)) x y

end TransitiveClosureSignature

/-- Open-world query answering under additional instance semantics. The finite facts `F₀` and
constraints `T` entail the Boolean first-order query `Q` when every active-domain instance that
contains an embedded copy of `F₀`, satisfies `T`, and has the required semantics also satisfies
`Q`.

The quantified embedding allows an extension to add domain elements while retaining the distinct
initial elements. This is the yes-instance predicate for the corresponding query-answering decision
problem. -/
def Entails {R : Type u} {C : Type v} (S : Signature R)
    (semantics : ∀ {M : Type v}, S.Instance M → Prop) (F₀ : S.FiniteFacts C)
    (T : S.language.Theory) (Q : S.language.Sentence) : Prop :=
  ∀ (M : Type v) (e : C ↪ M) (I : S.Instance M),
    I.IsActiveDomain → I.Extends e F₀ → I.Models T → semantics I → I.Realizes Q

/-- `QAtr`: query answering when every distinguished relation is transitive, without requiring
reflexivity. -/
def QAtr {R : Type u} {C : Type v} (S : Signature R) (F₀ : S.FiniteFacts C)
    (T : S.language.Theory) (Q : S.language.Sentence) : Prop :=
  Entails S (fun I => I.HasTransitiveDistinguished) F₀ T Q

/-- `QAtc`: query answering when every distinguished relation is the non-reflexive transitive
closure of its paired binary base relation. -/
def QAtc {R : Type u} {C : Type v} (S : TransitiveClosureSignature R)
    (F₀ : S.toSignature.FiniteFacts C) (T : S.toSignature.language.Theory)
    (Q : S.toSignature.language.Sentence) : Prop :=
  Entails S.toSignature
    (fun I => S.HasTransitiveClosureDistinguished I) F₀ T Q

/-- `QAlin`: query answering when every distinguished relation is a strict linear order on the
active domain. -/
def QAlin {R : Type u} {C : Type v} (S : Signature R) (F₀ : S.FiniteFacts C)
    (T : S.language.Theory) (Q : S.language.Sentence) : Prop :=
  Entails S (fun I => I.HasStrictLinearOrderDistinguished) F₀ T Q

end Cslib.Databases.QueryAnswering
