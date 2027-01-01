/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.EL
public import Mathlib.Data.Set.Operations

/-!
# ALC and EL knowledge bases under the unique name assumption

A knowledge base pairs a TBox with an ABox whose concept assertions are of concept names. Its
models interpret distinct individual names of the ABox by distinct elements.

## Main definitions

* `ABox.individuals`, `KnowledgeBase.individuals`: the individual names in an ABox or a
  knowledge base.
* `KnowledgeBase`: an ALC knowledge base.
* `KnowledgeBase.IsEL`: the knowledge bases whose TBox is in EL.
* `Interpretation.ModelsKnowledgeBase`: the models of a knowledge base.
* `KnowledgeBase.Consistent`: a knowledge base that has a model.

## Implementation notes

`Interpretation.individual` is defined on all individual names, while a model of a knowledge base
only has to interpret the names in its ABox. No condition here mentions the other names, so their
denotations are arbitrary; as the domain is nonempty, every assignment of the names in the ABox
extends to all names.

`Cslib.Logic.Modal.ALC.Consistent` does not make the unique name assumption;
`KnowledgeBase.Consistent` does.

## References

* [E. Botoeva et al., *Query inseparability for ALC ontologies*
  (§2, p. 5)][botoeva2019inseparability] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC

universe u v w d

section Individuals

variable {ConceptName : Type u} {Role : Type v} {Individual : Type w}

/-- The individual names in an assertion: `a` for `C(a)`, and `a` and `b` for `r(a, b)`. -/
def Assertion.individuals : Assertion ConceptName Role Individual → Set Individual
  | .concept _ a => {a}
  | .role _ a b => {a, b}

/-- The set `ind(A)` of the individual names that occur in the assertions of an ABox `A`.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
def ABox.individuals (A : ABox ConceptName Role Individual) : Set Individual :=
  {a | ∃ α ∈ A, a ∈ α.individuals}

end Individuals

/-- **ALC knowledge bases.** Over countably infinite alphabets of concept names, role names and
individual names, an ALC knowledge base `(T, A)` is an ALC TBox `T` together with an ABox `A`
whose assertions have the form `P(a)` for a concept name `P` or `r(a, b)` for a role name `r`.
Both are lists representing finite sets, whose order and repetitions do not matter.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
structure KnowledgeBase (ConceptName : Type u) (Role : Type v) (Individual : Type w)
    [Countable ConceptName] [Infinite ConceptName] [Countable Role] [Infinite Role]
    [Countable Individual] [Infinite Individual] where
  /-- The TBox, a finite collection of concept inclusions. -/
  tbox : TBox ConceptName Role
  /-- The ABox, a finite collection of assertions about individual names. -/
  abox : ABox ConceptName Role Individual
  /-- Concept assertions of the ABox are of concept names only, not of compound concepts. -/
  exists_eq_atom_of_mem : ∀ {C : Concept ConceptName Role} {a : Individual},
    Assertion.concept C a ∈ abox → ∃ P : ConceptName, C = .atom P

variable {ConceptName : Type u} {Role : Type v} {Individual : Type w}
  [Countable ConceptName] [Infinite ConceptName] [Countable Role] [Infinite Role]
  [Countable Individual] [Infinite Individual]

/-- The set `ind(K)` of the individual names in a knowledge base `K`: those in its ABox.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
def KnowledgeBase.individuals (K : KnowledgeBase ConceptName Role Individual) : Set Individual :=
  K.abox.individuals

/-- **EL knowledge bases.** An ALC knowledge base is in EL when its TBox is an EL TBox. Its ABox
needs no further condition, since its concept assertions are of concept names.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
def KnowledgeBase.IsEL (K : KnowledgeBase ConceptName Role Individual) : Prop :=
  K.tbox.IsEL

/-- **Models of a knowledge base.** An interpretation `I` is a model of the knowledge base
`K = (T, A)` when

* distinct individual names in `A` denote distinct elements of the domain (the unique name
  assumption);
* the extension of `C` is contained in the extension of `D` for every inclusion `C ⊑ D` of `T`;
* the element denoted by `a` is in the extension of `P` for every `P(a)` in `A`, and the elements
  denoted by `a` and `b` are related by `r` for every `r(a, b)` in `A`.

Individual names that do not occur in `A` are unconstrained, and may share a denotation with each
other or with names in `A`.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
def Interpretation.ModelsKnowledgeBase
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual)
    (K : KnowledgeBase ConceptName Role Individual) : Prop :=
  Set.InjOn I.individual K.individuals ∧ I.ModelsTBox K.tbox ∧ I.ModelsABox K.abox

/-- A knowledge base is consistent when it has a model, in which distinct individual names of its
ABox denote distinct elements. The universe `d` specifies the allowed domain types.

Source: [E. Botoeva et al., *Query inseparability for ALC ontologies*
(§2, p. 5)][botoeva2019inseparability] (not read; unverified). -/
def KnowledgeBase.Consistent (K : KnowledgeBase ConceptName Role Individual) : Prop :=
  ∃ I : Interpretation.{u, v, w, d} ConceptName Role Individual, I.ModelsKnowledgeBase K

end Cslib.Logic.Modal.ALC
