/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.FunctionalDependencies
public import CSLibExt.Databases.SafeConjunctiveQueries
public import Mathlib.Data.List.Cycle

/-!
# Attack graphs of Boolean conjunctive queries

The vertices are the distinct body atoms, not their positions in the body list. Attribute
closure runs on the finite type of variables occurring in the query. We remove the source
atom **before** taking the image in functional dependencies: two different atoms can give
the same dependency.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- Input to the attack graph construction: a self-join-free Boolean query over a finite
schema with one nonempty primary-key prefix per relation. The body may be empty. -/
structure AttackQuery (S : Schema) where
  /-- A conjunctive query with variables and constants. -/
  query : Query
  /-- Number of initial key positions, indexed by relation name. -/
  keyLength : ℕ → ℕ
  /-- Every schema relation has a nonempty key within its arity. -/
  key_bounds : ∀ r ∈ S.rels, 1 ≤ keyLength r ∧ keyLength r ≤ S.arity r
  /-- All variables are existentially quantified. -/
  boolean : query.head = []
  /-- Every atom names a schema relation and has the declared arity. -/
  typed : ∀ a ∈ query.atoms, a.1 ∈ S.rels ∧ a.2.length = S.arity a.1
  /-- Distinct atoms have distinct relation names. -/
  selfJoinFree : Set.InjOn Prod.fst (query.atoms : Set (ℕ × List Term))

/-- The edge and cycle predicates returned by `AttackQuery.attackGraph` on vertex type `V`. -/
structure AttackGraph (V : Type) where
  /-- Directed attacks. -/
  Edge : V → V → Prop
  /-- Attacks for which the source key determines the target key. -/
  WeakEdge : V → V → Prop
  /-- Attacks for which the source key does not determine the target key. -/
  StrongEdge : V → V → Prop
  /-- Simple directed cycles of length at least two. -/
  IsCycle : Cycle V → Prop
  /-- Directed cycles with only weak edges. -/
  WeakCycle : Cycle V → Prop
  /-- Directed cycles with at least one strong edge. -/
  StrongCycle : Cycle V → Prop

/-- **Attack graph of a self-join-free Boolean conjunctive query.**
Koutris and Wijsen give the following construction. Take a finite schema with a key consisting
of the first $k_R$ positions of each relation $R$ of arity $n_R$, where $1 \le k_R \le n_R$.
The vertices are the atoms of a possibly empty conjunction with all variables existentially
quantified. Each atom has the declared arity, variables and constants are distinct kinds of
terms, and no two distinct atoms name the same relation.

Write $V_H$ and $K_H$ for the variables of atom $H$ and of its key positions respectively.
For a set $S$ of atoms, $C_S(X)$ is the least set of query variables containing $X$ and
closed under $K_H \to V_H$ for every $H$ in $S$. Distinct atoms $F,G$ have an edge $F \to G$
exactly when a positive-length sequence of steps leads from $F$ to $G$, each step sharing a
variable outside the closure of $K_F$ under all atoms except $F$. Atoms may repeat in this
witness. The edge is weak if the closure of $K_F$ under **all** atoms contains $K_G$ and
strong otherwise. A cycle has at least two pairwise distinct vertices joined by directed
edges in cyclic order, including the return edge. It is weak if every edge is weak and
strong otherwise.

Source: [P. Koutris and J. Wijsen, *A Trichotomy in the Data Complexity of Certain Query
Answering for Conjunctive Queries* (PODS 2015, full version arXiv:1501.07864v1, §3, pp. 3–4;
§4, p. 5; Appendix A.1, pp. 24–25, proof of Lemma 18 for the closure construction)
(not read; unverified)][koutris2015trichotomy]. -/
def AttackQuery.attackGraph {S : Schema} (q : AttackQuery S) : AttackGraph ↥q.query.atoms :=
  let vars (ts : List Term) : Finset ↥q.query.bodyVars.toFinset :=
    Finset.univ.filter fun x => Term.var x.val ∈ ts
  let dep (a : q.query.atoms) : FD ↥q.query.bodyVars.toFinset :=
    ⟨vars (a.val.2.take (q.keyLength a.val.1)), vars a.val.2⟩
  let closure (s : Finset ↥q.query.atoms) := attrClosure (s.image dep)
  let edge (f g : q.query.atoms) : Prop :=
    let closed := closure (Finset.univ.erase f) (dep f).lhs
    f ≠ g ∧ Relation.TransGen (fun a b =>
      ∃ x ∈ (dep a).rhs, x ∈ (dep b).rhs ∧ x ∉ closed) f g
  let determines (f g : q.query.atoms) := (dep g).lhs ⊆ closure Finset.univ (dep f).lhs
  let weak (f g : q.query.atoms) := edge f g ∧ determines f g
  let cycle (r : q.query.atoms → q.query.atoms → Prop) (c : Cycle ↥q.query.atoms) :=
    c.Nodup ∧ 2 ≤ c.length ∧ c.Chain r
  { Edge := edge
    WeakEdge := weak
    StrongEdge := fun f g => edge f g ∧ ¬ determines f g
    IsCycle := cycle edge
    WeakCycle := cycle weak
    StrongCycle := fun c => cycle edge c ∧ ¬ c.Chain weak }

end Cslib.Databases.ConjunctiveQueries.WithConstants
