/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Graph_Algorithms/Pair_Graph.thy`, `thys/Graph_Algorithms/Vwalk.thy`,
`thys/Graph_Algorithms/Dist.thy`, `thys/Graph_Algorithms/Pair_Graph_Specs.thy`,
`thys/Graph_Algorithms/DFS.thy` and `thys/Graph_Algorithms/BFS_2.thy` (Archive of
Formal Proofs, entry `Elementary Graph Traversal Algorithms`,
https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs
(https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)

`src/HOL/Data_Structures/Set_Specs.thy` and `src/HOL/Data_Structures/Map_Specs.thy`
(Isabelle/HOL, `HOL-Data_Structures`), for the set and map specifications that
`SetData`, `Set2Ops`, `Set2Data` and `MapData` render:
Copyright (c) 1986-2026, University of Cambridge, Technische Universitaet Muenchen,
and contributors. All rights reserved.
Licensed under the 3-clause BSD license in Isabelle's `COPYRIGHT` file
(https://github.com/isabelle-prover/mirror-isabelle/blob/master/COPYRIGHT).
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Represented directed graphs: abstract graphs and data-structure interfaces

This module defines the vocabulary that the represented-graph modules share: an
abstract directed graph as a set of ordered pairs (`DGraph`), its vertices, walks,
reachability and distances, and abstract data-type interfaces for sets, maps and
adjacency maps. The companion `Graph` module proves the theory of these definitions,
including the abstraction theorems for adjacency maps.

## The vertex type and finiteness

The vertex type `V` is unrestricted. It may be infinite, and the definitions here
assume no `Fintype`, `DecidableEq`, `Hashable` or order on it. The abstract graph
`DGraph V` is just `Set (V × V)`, so it may also have infinitely many edges; nothing
in this module makes it finite.

Finiteness is a property of a particular represented graph, stated as hypotheses
rather than built into a type. `PairGraphData.finiteGraph` says that an adjacency map
stores a neighbourhood at only finitely many keys, and `PairGraphData.finiteVSets`
says that every value of the vertex-set type abstracts to a finite set. Together with
the graph invariant, those two hypotheses give finitely many abstract edges and
vertices (`PairGraphData.digraphAbs_finite` and `PairGraphData.finite_vertices` in
`Graph`), inside a vertex type that stays arbitrary. This differs from
`Cslib.Algorithms.Lean.DirectedAdjacency`, whose vertex list enumerates every element
of a therefore finite vertex type in a fixed order.

## Isolated vertices do not exist

Vertices are implicit in the edges. `dVs G` contains exactly the vertices that some
edge of `G` touches, so the empty graph has no vertices at all, and no graph can
record a vertex of degree zero. The rest of the vocabulary follows that convention:
a singleton list is a walk only when its vertex lies in `dVs G`, `reachable G u u`
requires `u ∈ dVs G`, and an adjacency map contributes a key with an empty stored
neighbourhood to its abstract graph only if some other vertex has an edge to that key.
Self-loops are allowed, since `(v, v)` is an ordinary pair; parallel edges are not
distinguishable, since the graph is a set of pairs.

## No hashing, no order, no enumeration

The interfaces hide how an implementation stores anything. `MapData` states update
and delete pointwise, rather than through `Function.update`, so the specification
itself needs no decidable equality on keys. `SetChooseData.sel` picks an element of a
nonempty represented set, but its specification doesn't say which one, and no
interface here enumerates a set or a map. Results proved against these interfaces
therefore can't depend on hash values, insertion history or a neighbour order; an
implementation that does have an order discharges the same specification fields and
inherits the results.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`, `dgraph`, `dVs`
  and `reachable`; theory `Vwalk`, `vwalk` and `vwalk_bet`; theory `Dist`, `distance` and
  `distance_set`; theory `Pair_Graph_Specs`, locale `Pair_Graph_Specs`; theory `DFS`,
  `DFS_state`; theory `BFS_2`, `BFS_state`)][abdulaziz2025graphtraversalafp], for the pair graph
  and reachability, walks, distances, the adjacency-map specification, and the search states.

The set and map specifications come from the `Set`, `Set2` and `Map` locales of Isabelle/HOL's
`HOL-Data_Structures` library (`Set_Specs.thy`, `Map_Specs.thy`), which that entry imports
through `Set_Addons`, `Set2_Addons` and `Map_Addons`. Isabelle locales become Lean structures
here: their specification fields are hypotheses carried by a structure value, and the rendering
adds no global assumptions.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

/-- A directed graph on a vertex type `V`, represented abstractly as a set of ordered
pairs of vertices. Vertices are implicit in the edges, so a graph has no isolated
vertices, and `V` itself is unrestricted: it may be infinite, and so may the edge
set.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dgraph`)][abdulaziz2025graphtraversalafp]. -/
abbrev DGraph (V : Type*) := Set (V × V)

/-- The vertices of `G`: those `v` for which some edge of `G` leaves or enters `v`.
A vertex that no edge touches isn't in `dVs G`, whatever `V` contains.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`dVs`)][abdulaziz2025graphtraversalafp]. -/
def dVs {V : Type*} (G : DGraph V) : Set V :=
  {v | ∃ u, (v, u) ∈ G ∨ (u, v) ∈ G}

/-- The out-neighbourhood of `u` in `G`: the targets `v` of edges `(u, v)` of `G`. It's
empty when `u` has no outgoing edge, including when `u ∉ dVs G`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`neighbourhood`)][abdulaziz2025graphtraversalafp]. -/
def neighbourhood {V : Type*} (G : DGraph V) (u : V) : Set V :=
  {v | (u, v) ∈ G}

/-- A list of vertices forming a walk in `G`. The empty list counts as a walk
vacuously; a singleton `[v]` counts only when `v ∈ dVs G`; and `u :: v :: vs` counts
when `(u, v) ∈ G` and `v :: vs` is a walk. Walks may repeat vertices and edges.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk`)][abdulaziz2025graphtraversalafp]. -/
inductive VWalk {V : Type*} (G : DGraph V) : List V → Prop where
  /-- The empty list is a walk in every graph. -/
  | nil : VWalk G []
  /-- A single vertex of the graph is a walk with no edges. -/
  | single {v : V} : v ∈ dVs G → VWalk G [v]
  /-- An edge into the head of a walk extends that walk at the front. -/
  | cons {u v : V} {vs : List V} : (u, v) ∈ G → VWalk G (v :: vs) →
      VWalk G (u :: v :: vs)

/-- `p` is a walk in `G` from `u` to `v`: `p` is a walk, `p` isn't empty, the head of
`p` is `u` and the last vertex of `p` is `v`. The endpoints use `List.head?` and
`List.getLast?`, so no default vertex is needed.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet`)][abdulaziz2025graphtraversalafp]. -/
def VWalkBet {V : Type*} (G : DGraph V) (u : V) (p : List V) (v : V) : Prop :=
  VWalk G p ∧ p ≠ [] ∧ p.head? = some u ∧ p.getLast? = some v

/-- `v` is reachable from `u` in `G`: `u` is a vertex of `G`, and the
reflexive-transitive closure of the edge relation relates `u` to `v`. The vertex
hypothesis matters only for the empty path, since any edge already puts its source in
`dVs G`; in particular `reachable G u u` holds exactly when `u ∈ dVs G`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable`)][abdulaziz2025graphtraversalafp]. -/
def reachable {V : Type*} (G : DGraph V) (u v : V) : Prop :=
  u ∈ dVs G ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ G) u v

/-- Reachability by one or more edges of `G`: the transitive closure of the edge
relation relates `u` to `v`. No separate vertex hypothesis is needed, because the
first edge supplies one.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph`,
`reachable1`)][abdulaziz2025graphtraversalafp]. -/
def reachable1 {V : Type*} (G : DGraph V) (u v : V) : Prop :=
  Relation.TransGen (fun a b => (a, b) ∈ G) u v

/-- The extended-natural distance from `u` to `v` in `G`: the infimum, over walks from
`u` to `v`, of the number of edges of the walk. The infimum ranges over the subtype of
such walks, so the distance is `⊤` when there is no walk, including when `u ∉ dVs G`.
The definition itself doesn't assert that a finite distance is attained.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance`)][abdulaziz2025graphtraversalafp]. -/
noncomputable def distance {V : Type*} (G : DGraph V) (u v : V) : ℕ∞ :=
  ⨅ p : {p // VWalkBet G u p v}, ((p.1.length - 1 : ℕ) : ℕ∞)

/-- `p` is a walk from `u` to `v` in `G` whose number of edges equals
`distance G u v`. The definition imposes no separate condition that the vertices of
`p` be distinct.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path`)][abdulaziz2025graphtraversalafp]. -/
def shortestPath {V : Type*} (G : DGraph V) (u : V) (p : List V) (v : V) : Prop :=
  distance G u v = ((p.length - 1 : ℕ) : ℕ∞) ∧ VWalkBet G u p v

/-- The distance from a set `U` of sources to `v` in `G`: the infimum of
`distance G u v` over `u ∈ U`, hence `⊤` when `U` is empty.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set`)][abdulaziz2025graphtraversalafp]. -/
noncomputable def distanceSet {V : Type*} (G : DGraph V) (U : Set V) (v : V) : ℕ∞ :=
  ⨅ u ∈ U, distance G u v

/-! ## Data-structure interfaces

The structures below keep the source's layering, because that layering says which
results assume what. `SetChooseData` is the basic set interface plus `sel`, and
`PairGraphData` is a map interface together with `SetChooseData`; the graph interface
never mentions union, intersection or difference. The binary set operations enter only
where a search asks for them, and there they act on the graph's own vertex sets.

`SetData`, `SetChooseData`, `MapData` and `PairGraphData` are the first layer. For the
second, `Set2Ops D` adds the binary operations to one particular `D : SetData α S`, so
a search can take `Set2Ops V VSet P.vset.toSetData` and thereby share the graph's
empty set, insert, delete, membership test, abstraction and invariant without copying
them or carrying equations between two copies. `Set2Data` remains as the standalone
bundle.

Every specification field about the abstraction assumes the representation invariant,
except where the field is about the empty representation or the invariant itself, and
with the one exception noted at `SetChooseData.choose`. Nothing here assumes that a
represented set is finite, that a map stores finitely many keys, or that elements and
keys can be compared, hashed or ordered. -/

/-- The basic set interface over elements `α` and representations `S`: an empty
representation, insert, delete, a Boolean membership test, an abstraction `tSet` to a
mathematical set and a representation invariant `invar`. On representations satisfying
the invariant, the abstraction sends the empty representation to `∅`, insert to
`{x} ∪ tSet s`, delete to `tSet s \ {x}`, and the membership test agrees with
membership in the abstraction; the empty representation satisfies the invariant, and
insert and delete preserve it.

Source: Isabelle/HOL's `HOL-Data_Structures` library (`Set_Specs.thy`, locale `Set`). -/
structure SetData (α S : Type*) where
  /-- The empty represented set. -/
  empty : S
  /-- Insert an element into a represented set. -/
  insert : α → S → S
  /-- Delete an element from a represented set. -/
  delete : α → S → S
  /-- Test whether an element belongs to a represented set. -/
  isin : S → α → Bool
  /-- The mathematical set that a representation stands for. -/
  tSet : S → Set α
  /-- The representation invariant. -/
  invar : S → Prop
  /-- The empty representation stands for the empty set. -/
  set_empty : tSet empty = ∅
  /-- On a well-formed representation, the membership test agrees with membership in
  the abstraction. -/
  set_isin : ∀ {s : S} {x : α}, invar s → (isin s x = true ↔ x ∈ tSet s)
  /-- Inserting into a well-formed representation adds exactly that element to the
  abstraction. -/
  set_insert : ∀ {s : S} {x : α}, invar s →
    tSet (insert x s) = {x} ∪ tSet s
  /-- Deleting from a well-formed representation removes exactly that element from the
  abstraction. -/
  set_delete : ∀ {s : S} {x : α}, invar s → tSet (delete x s) = tSet s \ {x}
  /-- The empty representation is well formed. -/
  invar_empty : invar empty
  /-- Insert preserves the representation invariant. -/
  invar_insert : ∀ {s : S} {x : α}, invar s → invar (insert x s)
  /-- Delete preserves the representation invariant. -/
  invar_delete : ∀ {s : S} {x : α}, invar s → invar (delete x s)

/-- Binary union, intersection and difference for a fixed basic set interface `D`,
stated against `D`'s own abstraction and invariant. Taking `D` as a parameter is the
sharing: a search that already has a graph `P` asks for `Set2Ops V VSet P.vset.toSetData`,
not for a second, unrelated set implementation. On well-formed representations the
three operations abstract to `∪`, `∩` and `\`, and each preserves the invariant.

Source: Isabelle/HOL's `HOL-Data_Structures` library (`Set_Specs.thy`, locale `Set2`); taking
the basic interface as a parameter is this module's split. -/
structure Set2Ops (α S : Type*) (D : SetData α S) where
  /-- The union of two represented sets. -/
  union : S → S → S
  /-- The intersection of two represented sets. -/
  inter : S → S → S
  /-- The difference of two represented sets. -/
  diff : S → S → S
  /-- On well-formed representations, union abstracts to set union. -/
  set_union : ∀ {s t : S}, D.invar s → D.invar t →
    D.tSet (union s t) = D.tSet s ∪ D.tSet t
  /-- On well-formed representations, intersection abstracts to set intersection. -/
  set_inter : ∀ {s t : S}, D.invar s → D.invar t →
    D.tSet (inter s t) = D.tSet s ∩ D.tSet t
  /-- On well-formed representations, difference abstracts to set difference. -/
  set_diff : ∀ {s t : S}, D.invar s → D.invar t →
    D.tSet (diff s t) = D.tSet s \ D.tSet t
  /-- Union preserves the representation invariant. -/
  invar_union : ∀ {s t : S}, D.invar s → D.invar t → D.invar (union s t)
  /-- Intersection preserves the representation invariant. -/
  invar_inter : ∀ {s t : S}, D.invar s → D.invar t → D.invar (inter s t)
  /-- Difference preserves the representation invariant. -/
  invar_diff : ∀ {s t : S}, D.invar s → D.invar t → D.invar (diff s t)

/-- A standalone set interface with binary operations: a basic set interface together
with `Set2Ops` on that same interface. The searches don't use this bundle, since their
graph has already fixed the basic set interface; they add a `Set2Ops` to it instead.

Source: Isabelle/HOL's `HOL-Data_Structures` library (`Set_Specs.thy`, locale `Set2`). -/
structure Set2Data (α S : Type*) extends SetData α S where
  /-- The binary operations, on the basic interface this bundle already carries. -/
  ops : Set2Ops α S toSetData

/-- A set interface with a choice operation: `SetData` plus `sel`, and nothing else.
`sel` is total, and the only thing required of it is that a representation other than
`empty` passes its own membership test at `sel s`. Which element `sel` returns isn't
specified, so no result proved against this interface can depend on a neighbour order,
and the value of `sel empty` is unconstrained.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`Set_Choose`)][abdulaziz2025graphtraversalafp]. -/
structure SetChooseData (α S : Type*) extends SetData α S where
  /-- Choose an element of a represented set. The operation is total, and on `empty`
  its value isn't specified. -/
  sel : S → α
  /-- A representation other than `empty` passes its membership test at the chosen
  element. As in the source, this field doesn't assume the representation invariant;
  the lemmas that turn it into a statement about `tSet` do. Note that the hypothesis is
  `s ≠ empty`, a statement about representations, not about the abstracted set. -/
  choose : ∀ {s : S}, s ≠ empty → isin s (sel s) = true

/-- The map interface used for adjacency maps: an empty map, update, delete, an
`Option`-valued lookup and a representation invariant, with no abstraction function,
because lookup already says what a map means.

The source states the update and delete specifications as function-update equations for
`lookup`. Lean's `Function.update` needs `DecidableEq K`, which the abstract map
shouldn't have to assume, so `lookup_update` and `lookup_delete` here say the same
thing pointwise: the value at the key, and agreement at every other key. When
`DecidableEq K` is available the two forms are equivalent by function extensionality,
splitting on whether the argument is the key. No field says that finitely many keys
are stored.

Source: Isabelle/HOL's `HOL-Data_Structures` library (`Map_Specs.thy`, locale `Map`); the
pointwise form of the update and delete fields is this module's. -/
structure MapData (K V M : Type*) where
  /-- The empty represented map. -/
  empty : M
  /-- Store a value at a key, replacing any value already stored there. -/
  update : K → V → M → M
  /-- Remove whatever is stored at a key. -/
  delete : K → M → M
  /-- Look up a key, returning `none` when the map stores nothing there. -/
  lookup : M → K → Option V
  /-- The representation invariant. -/
  invar : M → Prop
  /-- The empty map stores nothing at any key. -/
  lookup_empty : ∀ k, lookup empty k = none
  /-- Updating a well-formed map stores the new value at the key and leaves lookup at
  every other key unchanged. -/
  lookup_update : ∀ {m : M} {k : K} {v : V}, invar m →
    lookup (update k v m) k = some v ∧
      ∀ {k' : K}, k' ≠ k → lookup (update k v m) k' = lookup m k'
  /-- Deleting from a well-formed map leaves the key unstored and leaves lookup at
  every other key unchanged. -/
  lookup_delete : ∀ {m : M} {k : K}, invar m →
    lookup (delete k m) k = none ∧
      ∀ {k' : K}, k' ≠ k → lookup (delete k m) k' = lookup m k'
  /-- The empty map is well formed. -/
  invar_empty : invar empty
  /-- Update preserves the representation invariant. -/
  invar_update : ∀ {m : M} {k : K} {v : V}, invar m → invar (update k v m)
  /-- Delete preserves the representation invariant. -/
  invar_delete : ∀ {m : M} {k : K}, invar m → invar (delete k m)

/-- An adjacency-map graph interface on vertices `V`, adjacency maps `AdjMap` and
vertex sets `VSet`: a map from vertices to represented neighbourhoods, where the
neighbourhoods carry choice only. No binary set operations and no decidable equality,
hashing or order on vertices appear here, so the abstraction theorems in `Graph` assume
none of them. The structure carries no graph of its own; a graph is a value of `AdjMap`,
and the operations below take one explicitly.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
locale `Pair_Graph_Specs`)][abdulaziz2025graphtraversalafp]. -/
structure PairGraphData (V AdjMap VSet : Type*) where
  /-- The adjacency map: a represented map from vertices to neighbourhoods. -/
  adjmap : MapData V VSet AdjMap
  /-- The vertex sets used for neighbourhoods, with a choice operation. -/
  vset : SetChooseData V VSet

namespace PairGraphData

variable {V AdjMap VSet : Type*}
variable (P : PairGraphData V AdjMap VSet)

/-- An adjacency map is well formed when it satisfies the map invariant and every
neighbourhood it stores satisfies the vertex-set invariant. Vertices the map doesn't
store impose nothing.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`graph_inv`)][abdulaziz2025graphtraversalafp]. -/
def graphInv (G : AdjMap) : Prop :=
  P.adjmap.invar G ∧ ∀ v s, P.adjmap.lookup G v = some s → P.vset.invar s

/-- Only finitely many vertices have stored neighbourhoods in `G`. This is a hypothesis
about one map, not a property of the `AdjMap` type, and it doesn't by itself bound the
size of any neighbourhood.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
definition `finite_graph`)][abdulaziz2025graphtraversalafp]. -/
def finiteGraph (G : AdjMap) : Prop :=
  {v | P.adjmap.lookup G v ≠ none}.Finite

/-- Every value of the vertex-set type abstracts to a finite set. The quantifier ranges
over all of `VSet`, not only over well-formed representations or over the neighbourhoods
some map stores.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`finite_vsets`)][abdulaziz2025graphtraversalafp]. -/
def finiteVSets : Prop :=
  ∀ s : VSet, (P.vset.tSet s).Finite

/-- The neighbourhood `G` stores at `v`, or the empty represented set when `G` stores
nothing at `v`. Reading a missing key as empty is what lets the abstraction treat every
vertex alike, and it's also why an isolated vertex can't be recorded: storing an empty
neighbourhood and storing nothing give the same `neighb` everywhere.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`neighb`)][abdulaziz2025graphtraversalafp]. -/
def neighb (G : AdjMap) (v : V) : VSet :=
  (P.adjmap.lookup G v).getD P.vset.empty

/-- The abstract graph an adjacency map represents: the pairs `(u, v)` for which the
represented membership test accepts `v` in the neighbourhood of `u`. The definition goes
through the raw membership test rather than through `tSet`, and it assumes no invariant;
the abstraction lemmas in `Graph` rewrite it in terms of `tSet` under `graphInv`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`digraph_abs`)][abdulaziz2025graphtraversalafp]. -/
def digraphAbs (G : AdjMap) : DGraph V :=
  {e | P.vset.isin (P.neighb G e.1) e.2 = true}

/-- Insert the edge `(u, v)` into `G`, creating the neighbourhood of `u` when the map
doesn't store one. Adding an edge that's already present leaves the abstract graph
unchanged, though the representation need not be the one the map started with.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`add_edge`)][abdulaziz2025graphtraversalafp]. -/
def addEdge (G : AdjMap) (u v : V) : AdjMap :=
  match P.adjmap.lookup G u with
  | some s => P.adjmap.update u (P.vset.insert v s) G
  | none => P.adjmap.update u (P.vset.insert v P.vset.empty) G

/-- Delete the edge `(u, v)` from `G`. When the map doesn't store `u` at all, the map
comes back unchanged; otherwise the neighbourhood of `u` stays stored, even when the
deletion empties it.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`delete_edge`)][abdulaziz2025graphtraversalafp]. -/
def deleteEdge (G : AdjMap) (u v : V) : AdjMap :=
  match P.adjmap.lookup G u with
  | some s => P.adjmap.update u (P.vset.delete v s) G
  | none => G

end PairGraphData

/-! ## Search states

The two searches run as explicit state transitions, so their states are ordinary
structures over the same representation types. They live here, with the interfaces,
because a refinement argument has to relate states of two implementations without
importing either search's proofs. -/

/-- Whether a depth-first search has found its target.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`, datatype
`return`)][abdulaziz2025graphtraversalafp]. -/
inductive DFSReturn where
  /-- The search has reached its target. -/
  | reachable
  /-- The search hasn't reached its target. The state alone doesn't say whether the
  search is finished; that's what an empty stack adds. -/
  | notReachable
deriving DecidableEq, Repr

/-- The explicit program state of depth-first search: a stack holding the current
path with its head on top, the represented set of vertices already seen, and the return
flag. The stack is
a `List`, so its order is real data; which neighbour gets pushed is where an
implementation's unspecified `sel` shows through.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `DFS`,
`DFS_state`)][abdulaziz2025graphtraversalafp]. -/
structure DFSState (V VSet : Type*) where
  /-- The current path, with the vertex being explored at the head. -/
  stack : List V
  /-- The vertices the search has already seen. -/
  seen : VSet
  /-- Whether the search has found its target. -/
  ret : DFSReturn

/-- The explicit program state of breadth-first search: a parent map, the current
frontier, and the vertices visited so far. The parent map has the adjacency map's type,
so a search records parents with the same implementation that stores neighbourhoods, and
reads its result back through the same abstraction.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_state`)][abdulaziz2025graphtraversalafp]. -/
structure BFSState (AdjMap VSet : Type*) where
  /-- The parent map built so far. Its edges run from a vertex to the vertices the
  search discovered from it, so the map is a graph in its own right rather than a
  pointer per vertex. -/
  parents : AdjMap
  /-- The current frontier. -/
  current : VSet
  /-- The vertices already expanded. The frontier isn't part of it until the step that
  expands the frontier, so the vertices reached so far are the union of the two sets. -/
  visited : VSet

end Cslib.Algorithms.Lean.RepresentedGraph
