/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Databases.AcyclicSchema
public import CSLibExt.Databases.QueryDeterminacy
public import CSLibExt.Databases.TgdEgdChase
public import WantedExt.ComputerScience.QueryHypergraphWanted

/-!
# Semantic acyclicity under full tuple-generating dependencies

The question concerns equivalence on arbitrary instances, so both query answers and rule
satisfaction use structures with possibly infinite relations rather than finite chase tables.
-/

namespace Cslib.Databases.TgdEgdChase

open Cslib.Decidability ConjunctiveQueries.WithConstants

/-- **Semantic acyclicity under full tgds is undecidable.** Given a conjunctive query and a
finite set of full tuple-generating dependencies, no multi-stack machine decides whether some
acyclic conjunctive query over the same schema, of the same output arity, has the same answers
on every finite or infinite instance satisfying the dependencies. In a join tree the distinct
atoms are the nodes and those containing any given variable form a connected subtree. Constants
impose no connectivity condition. A query is acyclic if it has such a tree. A full dependency
has no head-only variables and requires every assignment matching its body to match its head.
Assignments fix constants and may send variables to constants or labelled nulls.

The coding convention here applies `Computability.encodeNat` to the `Encodable.encode` code of
four lists: positive relation arities, output variable indices, query body and rules. Relations
are indexed from zero in the arity list. Each rule pairs a body with a head. Each conjunction
is a nonempty list of atoms pairing a relation index with a list of arguments of the declared
arity. An argument $2i$ denotes constant $i$ (stored as $2i$) and $2i+1$ denotes variable $i$.
In instances, odd numbers represent labelled nulls. Output variables must occur in the body;
an empty output list gives a Boolean query. The rule list may be empty, and repeating a rule
has no effect. Malformed natural-number codes are rejected.

Source: [P. Barceló, G. Gottlob and A. Pieris, *Semantic Acyclicity Under Constraints*
(arXiv:1602.01366v2, §2, opening of §3, §3.1 and Theorem 7 in §3.2)][barcelo2016semanticArxiv].
[P. Barceló, G. Gottlob and A. Pieris, *Semantic Acyclicity Under Constraints*
(PODS 2016, pp. 343–354)][barcelo2016semantic] (not read; unverified). -/
public theorem_wanted not_tm2Decidable_semanticAcyclicity_full :
    let ConjCode := List (ℕ × List ℕ)
    let term (n : ℕ) : Term := if n % 2 = 0 then .const n else .var (n / 2)
    let atoms (xs : ConjCode) : List Atom := xs.map fun a ↦ (a.1, a.2.map term)
    let query (out : List ℕ) (body : ConjCode) : Query := ⟨out.map Term.var, atoms body⟩
    let rule (p : ConjCode × ConjCode) : TGD := ⟨atoms p.1, atoms p.2⟩
    let full (S : Schema) (t : TGD) :=
      (Query.mk [] t.body).Admissible S ∧ (Query.mk [] t.head).Admissible S ∧ t.exVars = []
    let holds (I : Structure) (t : TGD) :=
      ∀ σ, StructSatisfies I ⟨[], t.body⟩ σ → StructSatisfies I ⟨[], t.head⟩ σ
    ¬TM2Decidable fun n : ℕ ↦
      ∃ (arities out : List ℕ) (body : ConjCode) (rules : List (ConjCode × ConjCode)),
        let S : Schema := ⟨Finset.range arities.length, fun r ↦ arities[r]?.getD 0⟩
        let q := query out body
        let deps := rules.map rule
        Encodable.encode (arities, out, body, rules) = n ∧ (∀ a ∈ arities, 0 < a) ∧
        q.Admissible S ∧ (∀ t ∈ deps, full S t) ∧
        ∃ (out' : List ℕ) (body' : ConjCode),
          let q' := query out' body'
          q'.Admissible S ∧ q'.head.length = q.head.length ∧
          AcyclicSchema.HasJoinTree q'.hypergraphEdges ∧
          ∀ I : Structure, (∀ r, ∀ row ∈ I r, r ∈ S.rels ∧ row.length = S.arity r) →
            (∀ t ∈ deps, holds I t) → structAnswers I q = structAnswers I q'

end Cslib.Databases.TgdEgdChase
