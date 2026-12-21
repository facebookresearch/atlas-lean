/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.DisjunctiveExistentialRules

/-!
# Boolean query rewriting through a disjunctive mapping

Soundness uses the whole vocabulary. It is the completeness test and the predicates
available to the rewriting that change when only source data are considered.
-/

@[expose] public section

namespace Cslib.Databases

open TgdEgdChase ConjunctiveQueries.WithConstants DisjunctiveExistentialRule

/-- The yes-instances of disjunctive mapping rewritability. `S` and `T` are finite schemas
with disjoint predicate names. Constants come from `C`, a possibly infinite set of names.
The finite mapping `M` has bodies over `S` and all head alternatives over `T`. The input
`Q` is a finite union of Boolean conjunctive queries over `T`. Ill-typed inputs are rejected.

A rewriting is a set `W` of Boolean conjunctive queries, possibly infinite. For every finite
fact base over the combined schema, entailment of `W` alone must imply entailment of `Q`
with `M`. Completeness on a schema asks for the reverse implication on every fact base
over that schema. A finite complete rewriting using that schema is sought here with the
schema set to `S`: no target predicate may occur in `W`, and completeness is required
only on source facts. The empty union is allowed. This predicate specifies the decision
problem, not an algorithm for it.

Source: [M. Leclère, M.-L. Mugnier and G. Pérution-Kihli, *Query Rewriting with Disjunctive
Existential Rules and Mappings* (arXiv:2306.05973v1, §2, pp. 2–4 and §5, pp. 8–9,
before Theorem 6)][leclere2023disjunctive]. -/
def DisjunctiveMappingRewritable (S T : Schema) (C : Set ℕ)
    (M : Finset DisjunctiveExistentialRule) (Q : Finset Query) : Prop :=
  let over := fun (U : Schema) (A : List Atom) =>
    (∀ a ∈ A, a.1 ∈ U.rels ∧ a.2.length = U.arity a.1) ∧
    ∀ k ∈ (Query.mk [] A).consts, k ∈ C
  let boolean := fun (U : Schema) (q : Query) => q.head = [] ∧ over U q.body
  let both : Schema := ⟨S.rels ∪ T.rels, fun p => if p ∈ S.rels then S.arity p else T.arity p⟩
  let rewriting := fun (W : Set Query) =>
    (∀ q ∈ W, boolean both q) ∧
    ∀ F, over both F → Entails F ∅ W → Entails F M ↑Q
  let completeOn := fun (U : Schema) (W : Set Query) =>
    ∀ F, over U F → Entails F M ↑Q → Entails F ∅ W
  let ucqRewritableOn := fun (U : Schema) =>
    ∃ W : Set Query, W.Finite ∧ (∀ q ∈ W, boolean U q) ∧ rewriting W ∧ completeOn U W
  Disjoint S.rels T.rels ∧
    (∀ r ∈ M, over S r.body ∧ ∀ H ∈ r.heads, over T H) ∧
    (∀ q ∈ Q, boolean T q) ∧ ucqRewritableOn S

end Cslib.Databases
