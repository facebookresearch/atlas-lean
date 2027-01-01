/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.GeneralizedHypertreeDecompositions

/-!
# The characteristic of a conjunctive query

Let `q(x₁, …, x_k) = S₁(x̄₁), …, S_ℓ(x̄_ℓ)` be a full, self-join-free conjunctive query without
constants, with `k` distinct variables, `ℓ` atoms and `r` argument positions in total. Two
variables are adjacent when some atom contains both, and the connected components of `q` are those
of its query hypergraph under this adjacency. If there are `c` of them, the characteristic of `q`
is the integer `χ(q) = k + ℓ - r - c`.

## Main definitions

* `Query.IsFullSelfJoinFree`: the queries of the form above, with `ℓ ≥ 1` and no nullary atom.
* `Query.variableGraph`: the graph of adjacent variables; its connected components are the
  connected components of the query.
* `Query.componentCount`: the number `c` of connected components.
* `Query.IsConnected`: there is exactly one connected component.
* `Query.totalArity`: the sum `r` of the arities of the atoms.
* `Query.characteristic`: the characteristic `k + ℓ - r - c`.

## Main results

* `Query.IsFullSelfJoinFree.existsUnique_component`: all variables of an atom lie in one and the
  same connected component, so the components also split the atoms.
* `Query.IsFullSelfJoinFree.one_le_componentCount`: there is at least one connected component.
* `Query.IsConnected.characteristic_eq`: `χ(q) = k + ℓ - r - 1` for a connected query.

## Implementation notes

The definitions apply to every `Query`. The standing assumptions on `q` above are the separate
predicate `Query.IsFullSelfJoinFree`, which is a hypothesis only where it is needed. The hypergraph
`Query.hypergraph` identifies atoms with the same set of variables; this changes neither the
adjacency nor the components, and `ℓ` and `r` are read off the list of atoms instead.

## References

* [P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*
  (PODS 2013, authors' copy, §2.3, p. 4)][beame2013communication] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- **Full self-join-free conjunctive queries.** The queries
$q(x_1, \dots, x_k) = S_1(\bar x_1), \dots, S_\ell(\bar x_\ell)$ whose head lists distinct
variables $x_1, \dots, x_k$, whose body has $\ell \ge 1$ atoms with pairwise distinct relation names
and at least one argument each, in which no constant occurs, and in which the variables of the head
are exactly those of the body. A variable may be repeated within an atom.

Source: [P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*
(PODS 2013, authors' copy, §2.3, p. 4)][beame2013communication] (not read; unverified). -/
structure Query.IsFullSelfJoinFree (Q : Query) : Prop where
  /-- No constant occurs in the head or in the body. -/
  consts_eq_nil : Q.consts = []
  /-- No variable is repeated in the head. -/
  nodup_head : Q.head.Nodup
  /-- The query is full: every variable of the body occurs in the head. -/
  full : ∀ v ∈ Q.bodyVars, v ∈ Q.headVars
  /-- Every variable of the head occurs in some atom. -/
  safe : Q.Safe
  /-- There is at least one atom. -/
  body_ne_nil : Q.body ≠ []
  /-- Every atom has arity at least one. -/
  args_ne_nil : ∀ a ∈ Q.body, a.2 ≠ []
  /-- The query has no self-join: distinct atoms have distinct relation names. -/
  selfJoinFree : (Q.body.map Prod.fst).Nodup

/-- **Adjacent variables of a query.** The simple graph on the vertices of the query hypergraph,
that is, on the variables of the query, in which two distinct variables are adjacent when some atom
contains both of them. Its connected components are the connected components of the query. -/
def Query.variableGraph (Q : Query) : SimpleGraph Q.hypergraph.vertexSet where
  Adj x y := x ≠ y ∧ Q.hypergraph.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Number of connected components of a query.** The number $c$ of connected components of the
query hypergraph, where two variables are adjacent when some atom contains both of them. -/
noncomputable def Query.componentCount (Q : Query) : ℕ :=
  Nat.card Q.variableGraph.ConnectedComponent

/-- **Connected queries.** A query is connected when it has exactly one connected component,
$c = 1$. A query without variables has none, so it is not connected. -/
def Query.IsConnected (Q : Query) : Prop :=
  Q.componentCount = 1

/-- **Total arity of a query.** The sum $r = \sum_{j=1}^{\ell} r_j$ of the arities of the atoms
$S_1, \dots, S_\ell$ of a query. The arity $r_j$ is the number of argument positions of $S_j$, so
a variable repeated within an atom counts once for each position. -/
def Query.totalArity (Q : Query) : ℕ :=
  (Q.body.map fun a => a.2.length).sum

/-- **Query characteristic.** Let $q(x_1, \dots, x_k) = S_1(\bar x_1), \dots, S_\ell(\bar x_\ell)$
be a full, self-join-free conjunctive query without constants, with $k \ge 1$ distinct variables,
$\ell \ge 1$ atoms and total arity $r = \sum_{j=1}^{\ell} r_j$, where every arity satisfies
$r_j \ge 1$. Let $c$ be the number of connected components of its query hypergraph, in which two
variables are adjacent when some atom contains both of them. The characteristic of $q$ is the
integer
$$\chi(q) = k + \ell - r - c.$$

The formula is taken as the definition for every conjunctive query. In general $k$ counts the
distinct variables of the head and of the body, $\ell$ counts the listed atoms, and constants count
only towards the arities. The sign convention is that of the source below.

Source: [P. Beame, P. Koutris and D. Suciu, *Communication Steps for Parallel Query Processing*
(PODS 2013, authors' copy, §2.3, p. 4)][beame2013communication] (not read; unverified). -/
noncomputable def Query.characteristic (Q : Query) : ℤ :=
  Q.varOrder.length + Q.body.length - Q.totalArity - Q.componentCount

/-- **Connected queries by reachability.** A query is connected exactly when it has a variable and
any two of its variables are joined by a path of variables in which consecutive ones are adjacent,
that is, lie in a common atom. -/
theorem Query.isConnected_iff (Q : Query) : Q.IsConnected ↔ Q.variableGraph.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

/-- **Characteristic of a connected query.** A connected query with $k$ distinct variables, $\ell$
atoms and total arity $r$ has characteristic $\chi(q) = k + \ell - r - 1$. -/
theorem Query.IsConnected.characteristic_eq {Q : Query} (hQ : Q.IsConnected) :
    Q.characteristic = Q.varOrder.length + Q.body.length - Q.totalArity - 1 := by
  rw [Query.characteristic, hQ, Nat.cast_one]

namespace Query.IsFullSelfJoinFree

variable {Q : Query}

/-- Without constants and nullary atoms, every atom contains a variable. -/
private theorem exists_mem_vars (hQ : Q.IsFullSelfJoinFree) {a : ℕ × List Term} (ha : a ∈ Q.body) :
    ∃ v, v ∈ a.2.flatMap Term.vars := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (hQ.args_ne_nil a ha)
  cases t with
  | var v => exact ⟨v, List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self v⟩⟩
  | const c =>
    have hc : c ∈ Q.consts := List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨_, ht, List.mem_singleton_self c⟩⟩
    simp [hQ.consts_eq_nil] at hc

/-- The set of variables of an atom is a hyperedge of the query hypergraph. -/
private theorem vars_mem_edgeSet {a : ℕ × List Term} (ha : a ∈ Q.body) :
    ((a.2.flatMap Term.vars).toFinset : Set ℕ) ∈ Q.hypergraph.edgeSet :=
  ⟨a, ha, rfl⟩

/-- **Atoms and connected components.** In a full self-join-free query with at least one atom, no
nullary atom and no constant, the variables of each atom all lie in one connected component of the
query, and in only one. -/
theorem existsUnique_component (hQ : Q.IsFullSelfJoinFree) {a : ℕ × List Term} (ha : a ∈ Q.body) :
    ∃! C : Q.variableGraph.ConnectedComponent, ∀ x : Q.hypergraph.vertexSet,
      (x : ℕ) ∈ a.2.flatMap Term.vars → Q.variableGraph.connectedComponentMk x = C := by
  have he := vars_mem_edgeSet ha
  obtain ⟨v, hv⟩ := hQ.exists_mem_vars ha
  let y : Q.hypergraph.vertexSet := ⟨v, he.subset_vertexSet (by simpa using hv)⟩
  refine ⟨Q.variableGraph.connectedComponentMk y, fun x hx => ?_, fun C hC => (hC y hv).symm⟩
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨hxy, _, he, by simpa using hx, by simpa using hv⟩

/-- **A query has a connected component.** A full self-join-free query with at least one atom, no
nullary atom and no constant has $c \ge 1$ connected components. -/
theorem one_le_componentCount (hQ : Q.IsFullSelfJoinFree) : 1 ≤ Q.componentCount := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hQ.body_ne_nil
  obtain ⟨C, -⟩ := hQ.existsUnique_component ha
  have : Finite Q.hypergraph.vertexSet := Q.varOrder.toFinset.finite_toSet
  exact Nat.card_pos_iff.mpr ⟨⟨C⟩, inferInstance⟩

end Query.IsFullSelfJoinFree

end Cslib.Databases.ConjunctiveQueries.WithConstants
