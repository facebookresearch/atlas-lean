/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.SafeConjunctiveQueries
public import CSLibExt.ComputerScience.ConjunctiveQueryAnswers

/-!
# Conjunctive queries with inequalities

Syntax, active-domain evaluation, common-head unions and containment for conjunctive queries with
inequalities, built over the relational queries with constants of
`CSLibExt.Databases.ConjunctiveQueriesConstants`.

* `InequalityQuery`, `InequalityQuery.Admissible`, `InequalityQuery.answers`,
  `InequalityQuery.Contained`: queries with a finite inequality list `(v, t)` whose variables
  occur in body atoms, their whole-database active-domain answer sets and their containment
  relation.
* `InequalityUnion`, `InequalityUnion.answers`, `InequalityUnion.Contained`: nonempty unions of
  admissible queries with an exact common head tuple, their answer sets and their containment
  relation.
* `InequalityQuerySemantics`, `conjunctiveQueryWithInequalities`: the definition package fixing
  each component over a schema `S` to the corresponding definition.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*,
  preliminary version of 19 August 2022, Definitions 30.1 and 30.2 (pp. 272–273) and
  Definition 30.13 (p. 279), <https://github.com/pdm-book/community>.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Conjunctive query with an inequality list.** A relational query and a finite list of
inequalities `(v, t)`, meaning that the variable `v` differs from the term `t`. The inequality
list may be empty. -/
abbrev InequalityQuery := Query × List (ℕ × Term)

/-- **Admissible conjunctive query with inequalities.** An admissible relational query over `S`,
with each inequality's left variable and every variable of its right term occurring in a
relational atom. Constants are allowed on the right. Relational admissibility requires a
nonempty, schema-typed body and a variable-only head whose terms occur in the body. -/
def InequalityQuery.Admissible (S : Schema) (q : InequalityQuery) : Prop :=
  q.1.Admissible S ∧
    ∀ i ∈ q.2, i.1 ∈ q.1.bodyVars ∧ ∀ v ∈ i.2.vars, v ∈ q.1.bodyVars

/-- **Answers of a conjunctive query with inequalities.** The evaluated head tuples of
assignments sending the query variables into the whole database's active domain, satisfying
every relational atom and inequality. `Term.eval` fixes constants; variables outside the query
are unrestricted. For an admissible query, the relational variables include all inequality
variables. -/
def InequalityQuery.answers (D : DB) (q : InequalityQuery) : Set (List ℕ) :=
  {t | ∃ σ : Assign,
    (∀ v ∈ q.1.varOrder, σ v ∈ databaseActiveDomain D) ∧
    Satisfies D q.1 σ ∧
    (∀ i ∈ q.2, σ i.1 ≠ i.2.eval σ) ∧
    q.1.head.map (Term.eval σ) = t}

/-- **Union of conjunctive queries with inequalities.** A nonempty list of admissible queries
over `S`, each with exactly the head tuple `head`, including its order and repetitions, as in
`UCQAdmissible`. -/
abbrev InequalityUnion (S : Schema) (head : List Term) :=
  {qs : List {q : InequalityQuery // q.Admissible S} //
    qs ≠ [] ∧ ∀ q ∈ qs, q.val.1.head = head}

/-- **Answers of a union of conjunctive queries with inequalities.** The union of the answer
sets of all disjuncts of a nonempty common-head union. -/
def InequalityUnion.answers (S : Schema) (head : List Term) (D : DB)
    (qs : InequalityUnion S head) : Set (List ℕ) :=
  {t | ∃ q ∈ qs.val, t ∈ q.val.answers D}

/-- **Containment of conjunctive queries with inequalities.** Containment of admissible queries
over `S`: answer-set inclusion on every database. -/
def InequalityQuery.Contained (S : Schema)
    (q q' : {q : InequalityQuery // q.Admissible S}) : Prop :=
  ∀ D : DB, q.val.answers D ⊆ q'.val.answers D

/-- **Containment of unions of conjunctive queries with inequalities.** Containment of nonempty
admissible unions: answer-set inclusion on every database. -/
def InequalityUnion.Contained (S : Schema) (head head' : List Term)
    (qs : InequalityUnion S head) (qs' : InequalityUnion S head') : Prop :=
  ∀ D : DB, InequalityUnion.answers S head D qs ⊆
    InequalityUnion.answers S head' D qs'

/-- **Semantics of conjunctive queries with inequalities.** The class of admissible queries over
`S` together with its query and union answer semantics and containment relations, each fixed to
the corresponding definition. The class may be empty; the package does not select a query. The
domains of the union operations are `InequalityUnion S head`, enforcing nonemptiness and exact
common heads. -/
structure InequalityQuerySemantics (S : Schema) where
  /-- The class of queries over the schema. -/
  queries : Set InequalityQuery
  /-- The class consists exactly of the admissible queries. -/
  queries_eq : queries = {q | q.Admissible S}
  /-- Query answer sets on a database. -/
  queryAnswers : DB → InequalityQuery → Set (List ℕ)
  /-- Query answers use the whole-database active-domain semantics. -/
  queryAnswers_eq : queryAnswers = InequalityQuery.answers
  /-- Answer sets of nonempty admissible unions with an exact common head. -/
  unionAnswers : (head : List Term) → DB → InequalityUnion S head → Set (List ℕ)
  /-- Union answers are the union of the disjuncts' answer sets. -/
  unionAnswers_eq : unionAnswers = InequalityUnion.answers S
  /-- Containment restricted to admissible queries. -/
  queryContained : {q : InequalityQuery // q.Admissible S} →
    {q : InequalityQuery // q.Admissible S} → Prop
  /-- Query containment is answer-set inclusion on every database. -/
  queryContained_eq : queryContained = InequalityQuery.Contained S
  /-- Containment of nonempty admissible unions. -/
  unionContained : (head head' : List Term) →
    InequalityUnion S head → InequalityUnion S head' → Prop
  /-- Union containment is answer-set inclusion on every database. -/
  unionContained_eq : unionContained = InequalityUnion.Contained S

/-- **Conjunctive queries with inequalities.** The definition package over a schema `S`
specifies the class of queries by `InequalityQuery.Admissible`, query answers by
`InequalityQuery.answers`, nonempty unions with exactly a common head by `InequalityUnion`,
union answers by `InequalityUnion.answers`, and containment by `InequalityQuery.Contained`
and `InequalityUnion.Contained`. The fields of `InequalityQuerySemantics S` equate each
operation with that definition. An empty schema is allowed: its query class is empty.

The relational body is nonempty; the finite inequality list may be empty. Left operands
are body variables, and right operands are body variables or constants. Answers evaluate
the head under assignments into the whole database's active domain, fixing constants
and satisfying every atom and inequality. Nonempty common-head unions return the union
of their answers. Both containment relations compare answers on every database.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris,
*Database Theory: Querying Data*, preliminary version of 19 August 2022,
Definitions 30.1 and 30.2 (pp. 272–273) and Definition 30.13 (p. 279),
<https://github.com/pdm-book/community>. -/
def conjunctiveQueryWithInequalities (S : Schema) : InequalityQuerySemantics S where
  queries := {q | q.Admissible S}
  queries_eq := rfl
  queryAnswers := InequalityQuery.answers
  queryAnswers_eq := rfl
  unionAnswers := InequalityUnion.answers S
  unionAnswers_eq := rfl
  queryContained := InequalityQuery.Contained S
  queryContained_eq := rfl
  unionContained := InequalityUnion.Contained S
  unionContained_eq := rfl

end Cslib.Databases.ConjunctiveQueries.WithConstants
