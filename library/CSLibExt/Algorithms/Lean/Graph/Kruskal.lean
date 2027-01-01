/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UnionFind
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Deterministic Kruskal spanning forests

This module implements Kruskal's algorithm for a finite graph with vertices
`Fin n`. Input endpoints are natural numbers: an edge is admitted only when
both endpoints are below `n`. Consequently malformed endpoints are ignored,
self-loops are well-formed but rejected as cycle-forming, and parallel edges
remain distinct through their input ordinals.

Valid edges are merge-sorted lexicographically by `(weight, input ordinal)`; keys are
unique because they contain the input ordinal, so the processing order is deterministic.
The scan uses the persistent union-find API to test
whether an edge joins two current components and to merge those components.

`Connected`, `Acyclic`, and `Spans` are declarative properties of edge lists.
The checked theorems prove source containment, acyclicity, component spanning,
the stable nondecreasing processing order, and the standard Kruskal cut
property: every accepted edge is light among all valid edges crossing the
current partition. `kruskal_minimal` proves minimum total weight among all canonical
spanning forests for the retained natural-number weights, by the CLRS cut-exchange argument.
The executable merge sort uses `O(E log E)` key comparisons, followed by one
union-find query per valid edge; this module makes no RAM or inverse-Ackermann
claim because the imported union-find deliberately has neither path compression
nor union by rank.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Kruskal

open UnionFind

/-- **Raw input edge.** A raw edge is an undirected weighted input edge given by three natural
numbers: two endpoints, which are not yet checked to be vertices of the graph, and a weight. -/
public structure RawEdge where
  /-- First endpoint. -/
  source : Nat
  /-- Second endpoint. -/
  target : Nat
  /-- Nonnegative edge weight. -/
  weight : Nat
deriving DecidableEq, Repr

/-- **Kruskal input graph.** For a natural number $n$, an input graph on the vertices
$\{0, \dots, n-1\}$ consists of a list of raw edges, kept in input order; the same pair of
endpoints may occur on several edges.

The endpoints of a raw edge are natural numbers and are not required to be below $n$. -/
public structure Graph (n : Nat) where
  /-- Input edges in deterministic order. -/
  rawEdges : List RawEdge
deriving DecidableEq, Repr

/-- **Weighted edge.** A weighted edge on the vertices $\{0, \dots, n-1\}$ consists of an ordinal,
a natural number recording its zero-based position in the original input list, two endpoints in
$\{0, \dots, n-1\}$, and a natural-number weight. -/
public structure WeightedEdge (n : Nat) where
  /-- Zero-based position in the original input list. -/
  ordinal : Nat
  /-- Validated first endpoint. -/
  source : Fin n
  /-- Validated second endpoint. -/
  target : Fin n
  /-- Nonnegative edge weight. -/
  weight : Nat
deriving DecidableEq, Repr

/-- **Sorting key of a weighted edge.** The sorting key of a weighted edge $e$ is the pair
$(w(e), i(e)) \in \mathbb{N} \times \mathbb{N}$ of its weight $w(e)$ and its input ordinal $i(e)$,
the zero-based position of $e$ in the original input edge list.

Keys are compared lexicographically. -/
public def WeightedEdge.key {n : Nat} (edge : WeightedEdge n) : Nat × Nat :=
  (edge.weight, edge.ordinal)

/-- **Lexicographic order on edge keys.** For pairs of natural numbers $(w, i)$ and $(w', i')$,
$(w, i) \preceq (w', i')$ holds when $w < w'$, or $w = w'$ and $i \le i'$. This is the
non-strict lexicographic order on $\mathbb{N} \times \mathbb{N}$; Kruskal's algorithm applies it to
keys (weight, input ordinal). -/
public def KeyLE (left right : Nat × Nat) : Prop :=
  left.1 < right.1 ∨ (left.1 = right.1 ∧ left.2 ≤ right.2)

/-- Lexicographic key comparison is decidable. -/
public instance keyLEDecidable (left right : Nat × Nat) : Decidable (KeyLE left right) := by
  unfold KeyLE
  infer_instance

/-- **Decoding a raw edge at an ordinal.** Given natural numbers $n$ and $i$ and a raw edge
with source $s$, target $t$ and weight $w$, decoding at ordinal $i$ returns the validated
edge on the vertices $\{0, \dots, n-1\}$ with ordinal $i$, source $s$, target $t$ and
weight $w$ when $s < n$ and $t < n$, and returns no edge otherwise. -/
public def decodeAt (n ordinal : Nat) (edge : RawEdge) : Option (WeightedEdge n) :=
  if hs : edge.source < n then
    if ht : edge.target < n then
      some {
        ordinal := ordinal
        source := ⟨edge.source, hs⟩
        target := ⟨edge.target, ht⟩
        weight := edge.weight
      }
    else none
  else none

/-- **Validating an edge list from a given ordinal.** Given $n$, a starting ordinal $o$ and a
list of raw edges $e_0, e_1, \dots, e_{m-1}$, this returns, in input order, the weighted edges on
the vertices $\{0, \dots, n-1\}$ obtained from those $e_k$ whose two endpoints are both less than
$n$; each keeps the endpoints and weight of $e_k$ and carries the ordinal $o + k$. Edges with an
endpoint at least $n$ are omitted, but they still count towards the ordinals of later edges. -/
public def validEdgesFrom (n ordinal : Nat) : List RawEdge → List (WeightedEdge n)
  | [] => []
  | edge :: rest =>
      match decodeAt n ordinal edge with
      | none => validEdgesFrom n (ordinal + 1) rest
      | some decoded => decoded :: validEdgesFrom n (ordinal + 1) rest

/-- **Valid edges of an input graph.** For a graph $G$ on the vertices $\{0, \dots, n-1\}$ given
by its list of raw edges $e_0, e_1, \dots, e_{m-1}$, the valid edges of $G$ are, in input order,
the weighted edges obtained from those $e_k$ whose two endpoints are both less than $n$; each
keeps the endpoints and weight of $e_k$ and carries its zero-based input ordinal $k$. Edges with an
endpoint at least $n$ are omitted. -/
public def validEdges {n : Nat} (graph : Graph n) : List (WeightedEdge n) :=
  validEdgesFrom n 0 graph.rawEdges

/-- **Sorting edges by weight and input position.** Sorting a list of validated edges is merge
sort with the comparison $(w, i) \preceq (w', i')$ if $w < w'$, or $w = w'$ and $i \le i'$, applied
to the pairs (weight, input position) of the edges. -/
public def sortEdges {n : Nat} (edges : List (WeightedEdge n)) : List (WeightedEdge n) :=
  List.mergeSort edges (fun left right => decide (KeyLE left.key right.key))

/-- **Valid edges in Kruskal order.** For a finite weighted multigraph $G$ on the vertices
$\{0, \dots, n-1\}$, the ordered edges of $G$ are its valid input edges (those whose endpoints
are both less than $n$), sorted by merge sort in lexicographic order of (weight, input position):
by nondecreasing weight, with edges of equal weight in input order. -/
public def orderedEdges {n : Nat} (graph : Graph n) : List (WeightedEdge n) :=
  sortEdges (validEdges graph)

private theorem keyLE_total (left right : Nat × Nat) :
    KeyLE left right ∨ KeyLE right left := by
  simp only [KeyLE]
  omega

private theorem mem_sortEdges_iff {n : Nat} (edge : WeightedEdge n)
    (edges : List (WeightedEdge n)) : edge ∈ sortEdges edges ↔ edge ∈ edges :=
  (List.mergeSort_perm edges _).mem_iff

private theorem pairwise_sortEdges {n : Nat} (edges : List (WeightedEdge n)) :
    (sortEdges edges).Pairwise fun left right => KeyLE left.key right.key := by
  have hs := List.pairwise_mergeSort
    (le := fun left right : WeightedEdge n => decide (KeyLE left.key right.key))
    (by simp only [KeyLE, decide_eq_true_eq]; omega)
    (by simp only [KeyLE, Bool.or_eq_true, decide_eq_true_eq]; omega) edges
  simpa [sortEdges] using hs

/-- **Discrete parent forest.** The initial forest on the vertices $\{0, \dots, n-1\}$ is
the parent forest in which every vertex is its own parent, so every vertex is a root, and
whose depth certificate is $0$ at every vertex. -/
public def initialForest (n : Nat) : Forest n where
  parent vertex := vertex
  depth _ := 0
  parent_lt _ h := False.elim (h rfl)

/-- **Connectivity by a newest-first edge list.** Connectivity of vertices $u$ and $v$ of
$\{0, \dots, n-1\}$ by a list of validated edges, read newest first, is defined by recursion
on the list. By the empty list, $u$ and $v$ are connected exactly when $u = v$. By a list
whose first edge $e$ has source $a$ and target $b$ and whose remaining edges form the list
$L$, the vertices $u$ and $v$ are connected when $u$ and $v$ are connected by $L$, or $u$ is
connected to $a$ and $v$ is connected to $b$ by $L$, or $u$ is connected to $b$ and $v$ is
connected to $a$ by $L$. -/
public def ConnectedRev {n : Nat} : List (WeightedEdge n) → Fin n → Fin n → Prop
  | [], left, right => left = right
  | edge :: edges, left, right =>
      ConnectedRev edges left right ∨
        (ConnectedRev edges left edge.source ∧
          ConnectedRev edges right edge.target) ∨
        (ConnectedRev edges left edge.target ∧
          ConnectedRev edges right edge.source)

/-- **Connectivity by an edge list.** Vertices $u$ and $v$ of $\{0, \dots, n-1\}$ are
connected by a list $e_1, \dots, e_k$ of validated edges when they are connected by the
reversed list $e_k, \dots, e_1$ in the sense of connectivity by a newest-first edge list. -/
public def Connected {n : Nat} (edges : List (WeightedEdge n))
    (left right : Fin n) : Prop :=
  ConnectedRev edges.reverse left right

/-- **Acyclicity of a newest-first edge list.** A list $e_1, \dots, e_k$ of validated edges
on the vertices $\{0, \dots, n-1\}$, read newest first, is newest-first acyclic when, for
every $i$, the endpoints of $e_i$ are not connected by the later list $e_{i+1}, \dots, e_k$
in the sense of connectivity by a newest-first edge list. -/
public def AcyclicRev {n : Nat} : List (WeightedEdge n) → Prop
  | [] => True
  | edge :: edges =>
      ¬ConnectedRev edges edge.source edge.target ∧ AcyclicRev edges

/-- **Acyclic edge list.** A list $e_1, \dots, e_k$ of validated edges on the vertices
$\{0, \dots, n-1\}$ is acyclic when, for every $i$, the endpoints of $e_i$ are not connected
by the preceding edges $e_1, \dots, e_{i-1}$, in the sense of connectivity by an edge list. -/
public def Acyclic {n : Nat} (edges : List (WeightedEdge n)) : Prop :=
  AcyclicRev edges.reverse

/-- **Edge lists spanning a graph.** A list $L$ of validated edges spans a finite weighted
multigraph $G$ on the vertices $\{0, \dots, n-1\}$ when, for every valid input edge of $G$ (one
whose endpoints are both less than $n$), the two endpoints of that edge are connected using the
edges of $L$. -/
public def Spans {n : Nat} (graph : Graph n) (edges : List (WeightedEdge n)) : Prop :=
  ∀ edge ∈ validEdges graph, Connected edges edge.source edge.target

/-- **Spanning forest of an input graph.** For an input graph $G$ on the vertices
$\{0, \dots, n-1\}$, a list $F$ of validated edges is a spanning forest of $G$ when every
edge of $F$ is a valid edge of $G$, $F$ is acyclic, and $F$ spans $G$: for every valid edge
of $G$, its endpoints are connected by $F$. -/
public def IsSpanningForest {n : Nat} (graph : Graph n)
    (edges : List (WeightedEdge n)) : Prop :=
  (∀ edge ∈ edges, edge ∈ validEdges graph) ∧ Acyclic edges ∧ Spans graph edges

/-- **Ordered spanning forest.** For an input graph $G$ on the vertices $\{0, \dots, n-1\}$,
a list $e_1, \dots, e_k$ of validated edges is an ordered spanning forest of $G$ when it is a
spanning forest of $G$ and its keys are nondecreasing: for all $i < j$, the key of $e_i$ is
at most the key of $e_j$, where the key of an edge with weight $w$ and input ordinal $o$ is
the pair $(w, o)$ and keys are compared lexicographically. -/
public def IsOrderedSpanningForest {n : Nat} (graph : Graph n)
    (edges : List (WeightedEdge n)) : Prop :=
  IsSpanningForest graph edges ∧
    edges.Pairwise fun left right => KeyLE left.key right.key

/-- **Total weight of a Kruskal edge list.** The total weight of a list of validated edges is the
sum of the weights of its entries, each entry counted once, so parallel edges and repeated
entries each contribute their weight. -/
public def totalWeight {n : Nat} (edges : List (WeightedEdge n)) : Nat :=
  (edges.map WeightedEdge.weight).sum

private def partitionRev {n : Nat} : List (WeightedEdge n) → Forest n
  | [] => initialForest n
  | edge :: edges => union (partitionRev edges) edge.source edge.target

private theorem partitionRev_equivalent_iff_connectedRev {n : Nat}
    (edges : List (WeightedEdge n)) (left right : Fin n) :
    Equivalent (partitionRev edges) left right ↔ ConnectedRev edges left right := by
  induction edges generalizing left right with
  | nil =>
      simp [partitionRev, ConnectedRev, initialForest, Equivalent, find]
  | cons edge edges induction =>
      simpa only [partitionRev, ConnectedRev, induction] using
        (equivalent_union_iff (partitionRev edges) edge.source edge.target left right)

private theorem connectedRev_refl {n : Nat} (edges : List (WeightedEdge n))
    (vertex : Fin n) : ConnectedRev edges vertex vertex :=
  (partitionRev_equivalent_iff_connectedRev edges vertex vertex).mp rfl

/-! `State` and `scan` expose the executable fold so clients can inspect its final partition. -/

/-- **Kruskal scan state.** A state of the Kruskal scan on the vertices $\{0, \dots, n-1\}$
consists of a union-find parent forest on these vertices, which records the current partition,
and the list of edges accepted so far, newest first. -/
public structure State (n : Nat) where
  /-- Current endpoint partition. -/
  forest : Forest n
  /-- Accepted edges, newest first. -/
  chosenRev : List (WeightedEdge n)

/-- **One Kruskal step.** Let $s$ be a Kruskal scan state and $e$ a validated edge with endpoints
$u$ and $v$. If $u$ and $v$ are equivalent in the union-find forest of $s$, processing $e$ leaves
$s$ unchanged. Otherwise $e$ is accepted: the new forest is the union of $u$ and $v$ in the forest
of $s$, and $e$ is put at the front of the list of accepted edges. -/
public def State.step {n : Nat} (state : State n) (edge : WeightedEdge n) : State n :=
  if Equivalent state.forest edge.source edge.target then state
  else {
    forest := union state.forest edge.source edge.target
    chosenRev := edge :: state.chosenRev
  }

/-- **Scanning a list of edges.** Starting from a Kruskal scan state $s$, scanning a list of
validated edges $e_1, \dots, e_k$ applies one Kruskal step to each edge in list order: the scan
of the empty list returns $s$, and the scan of $e_1, \dots, e_k$ is the scan of $e_2, \dots, e_k$
from the state obtained by processing $e_1$ in $s$. -/
public def scan {n : Nat} : State n → List (WeightedEdge n) → State n
  | state, [] => state
  | state, edge :: rest => scan (state.step edge) rest

/--
**Greedy cut property of Kruskal's scan.** Let $G$ be an input graph on the vertices
$\{0, \dots, n-1\}$, give each valid edge with weight $w$ and input ordinal $o$ the key
$(w, o)$, and compare keys lexicographically. The graph $G$ has the greedy cut property when
the following holds for every way of splitting the valid edges of $G$, sorted by key, into an
initial segment, an edge $e$ and a final segment. Let $P$ be the union-find partition obtained
by scanning the initial segment from the discrete parent forest with no accepted edges. If the
endpoints of $e$ lie in different classes of $P$, then the key of $e$ is at most the key of
every valid edge of $G$ whose endpoints lie in different classes of $P$.
-/
public def HasGreedyCutProperty {n : Nat} (graph : Graph n) : Prop :=
  ∀ before edge after,
    orderedEdges graph = before ++ edge :: after →
    ¬Equivalent (scan ⟨initialForest n, []⟩ before).forest edge.source edge.target →
    ∀ candidate ∈ validEdges graph,
      ¬Equivalent (scan ⟨initialForest n, []⟩ before).forest
        candidate.source candidate.target →
      KeyLE edge.key candidate.key

private def ScanInvariant {n : Nat} (state : State n) : Prop :=
  state.forest = partitionRev state.chosenRev

private theorem ScanInvariant.equivalent_iff {n : Nat} {state : State n}
    (invariant : ScanInvariant state) (left right : Fin n) :
    Equivalent state.forest left right ↔ ConnectedRev state.chosenRev left right :=
  invariant ▸ partitionRev_equivalent_iff_connectedRev state.chosenRev left right

/-- **Scan specification.** Scan a list of edges from a state whose forest is obtained from the
discrete forest by merging the endpoints of its accepted edges, oldest first. The final state has
the same property; if the initial accepted edges are newest-first acyclic, so are the final ones;
vertices connected by the initial accepted edges are connected by the final ones; and the final
accepted edges connect the endpoints of every scanned edge. -/
private theorem scan_spec {n : Nat} (state : State n) (invariant : ScanInvariant state)
    (edges : List (WeightedEdge n)) :
    ScanInvariant (scan state edges) ∧
      (AcyclicRev state.chosenRev → AcyclicRev (scan state edges).chosenRev) ∧
      (∀ left right, ConnectedRev state.chosenRev left right →
        ConnectedRev (scan state edges).chosenRev left right) ∧
      ∀ edge ∈ edges, ConnectedRev (scan state edges).chosenRev edge.source edge.target := by
  induction edges generalizing state with
  | nil => exact ⟨invariant, id, fun _ _ => id, by simp⟩
  | cons edge rest induction =>
      rw [scan]
      by_cases joined : Equivalent state.forest edge.source edge.target
      · have same : state.step edge = state := by simp [State.step, joined]
        have linked := (invariant.equivalent_iff _ _).mp joined
        obtain ⟨next, acyclic, mono, processed⟩ := induction state invariant
        rw [same]
        exact ⟨next, acyclic, mono, List.forall_mem_cons.mpr ⟨mono _ _ linked, processed⟩⟩
      · obtain ⟨next, acyclic, mono, processed⟩ := induction (state.step edge)
          (by simp_all [ScanInvariant, State.step, partitionRev])
        have separated := (invariant.equivalent_iff _ _).not.mp joined
        have chosen : (state.step edge).chosenRev = edge :: state.chosenRev := by
          simp [State.step, joined]
        rw [chosen] at acyclic mono
        exact ⟨next, fun h => acyclic ⟨separated, h⟩, fun _ _ h => mono _ _ (Or.inl h),
          List.forall_mem_cons.mpr ⟨mono _ _ (Or.inr (Or.inl ⟨connectedRev_refl _ _,
            connectedRev_refl _ _⟩)), processed⟩⟩

private theorem scan_decompose {n : Nat} (state : State n)
    (edges : List (WeightedEdge n)) :
    ∃ picked : List (WeightedEdge n), picked.Sublist edges ∧
      (scan state edges).chosenRev = picked.reverse ++ state.chosenRev := by
  induction edges generalizing state with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [scan]⟩
  | cons edge rest induction =>
      obtain ⟨picked, sublist, chosen⟩ := induction (state.step edge)
      by_cases joined : Equivalent state.forest edge.source edge.target
      · exact ⟨picked, sublist.cons edge, by simpa [scan, State.step, joined] using chosen⟩
      · exact ⟨edge :: picked, sublist.cons_cons edge,
          by simpa [scan, State.step, joined] using chosen⟩

/-- **Kruskal's algorithm.** For a finite weighted multigraph $G$ on the vertices
$\{0, \dots, n-1\}$, Kruskal's algorithm starts from the partition of the vertices into
singletons and processes the valid input edges of $G$ (those whose endpoints are both less than
$n$) in lexicographic order of (weight, input position). An edge whose endpoints lie in different
classes of the current partition is accepted and its two classes are merged; an edge whose
endpoints lie in the same class is skipped. The result is the list of accepted edges in the order
in which they were processed. -/
public def kruskal {n : Nat} (graph : Graph n) : List (WeightedEdge n) :=
  (scan ⟨initialForest n, []⟩ (orderedEdges graph)).chosenRev.reverse

private theorem kruskal_sublist_ordered {n : Nat} (graph : Graph n) :
    (kruskal graph).Sublist (orderedEdges graph) := by
  obtain ⟨picked, sublist, chosen⟩ := scan_decompose ⟨initialForest n, []⟩ (orderedEdges graph)
  simpa [kruskal, chosen] using sublist

/-- Kruskal selects at most one occurrence per valid input occurrence. -/
public theorem kruskal_length_le_validEdges {n : Nat} (g : Graph n) :
    (kruskal g).length ≤ (validEdges g).length :=
  (kruskal_sublist_ordered g).length_le.trans_eq (List.mergeSort_perm (validEdges g) _).length_eq

/-- **Kruskal selects only valid input edges.** For every graph $G$ on $n$ vertices, every edge
in the list returned by Kruskal's algorithm on $G$ is a valid edge of $G$: an input edge whose
two endpoints are both below $n$, carrying its input ordinal. -/
public theorem kruskal_edge_mem_valid {n : Nat} (graph : Graph n)
    {edge : WeightedEdge n} (selected : edge ∈ kruskal graph) :
    edge ∈ validEdges graph :=
  (mem_sortEdges_iff edge (validEdges graph)).mp ((kruskal_sublist_ordered graph).mem selected)

/-- **Kruskal's output is acyclic.** For every graph $G$, the edge list returned by Kruskal's
algorithm on $G$ is acyclic: each edge in it joins two vertices that are not connected by the
edges before it in the list. -/
public theorem kruskal_acyclic {n : Nat} (graph : Graph n) :
    Acyclic (kruskal graph) := by
  simpa [Acyclic, kruskal] using
    (scan_spec ⟨initialForest n, []⟩ rfl (orderedEdges graph)).2.1 trivial

/-- **Kruskal's selected edges span the graph.** For every finite weighted multigraph $G$ on the
vertices $\{0, \dots, n-1\}$, given by its list of input edges, and every valid input edge of $G$
(one whose endpoints are both less than $n$), the two endpoints of that edge are connected by the
edges that Kruskal's algorithm selects on $G$.

The graph $G$ need not be connected. -/
public theorem kruskal_spans {n : Nat} (graph : Graph n) :
    Spans graph (kruskal graph) := by
  intro edge inValid
  simpa [Connected, kruskal] using (scan_spec ⟨initialForest n, []⟩ rfl
    (orderedEdges graph)).2.2.2 edge ((mem_sortEdges_iff edge (validEdges graph)).mpr inValid)

/-- **Kruskal's output is sorted by key.** For every graph $G$, if an edge $e$ comes before an
edge $f$ in the list returned by Kruskal's algorithm on $G$, then $e$ has smaller weight than
$f$, or the same weight as $f$ and input ordinal at most that of $f$. -/
public theorem kruskal_pairwise_key_le {n : Nat} (graph : Graph n) :
    (kruskal graph).Pairwise fun left right => KeyLE left.key right.key := by
  exact (pairwise_sortEdges (validEdges graph)).sublist (kruskal_sublist_ordered graph)

/-- **Kruskal's greedy cut property.** Let $G$ be a graph and let $e_1, \dots, e_m$ be its valid
edges sorted lexicographically by key (weight, then input ordinal). For a position $k$, let
$P_k$ be the partition of the vertices given by the union-find forest after Kruskal's scan,
started from the discrete forest, has processed $e_1, \dots, e_{k-1}$. If the endpoints of $e_k$
lie in different classes of $P_k$, then for every valid edge $c$ of $G$ whose endpoints lie in
different classes of $P_k$, the key of $e_k$ is lexicographically at most the key of $c$: either
$e_k$ has smaller weight than $c$, or the same weight and input ordinal at most that of $c$. -/
public theorem kruskal_greedy_cut_property {n : Nat} (graph : Graph n) :
    HasGreedyCutProperty graph := by
  intro before edge after decomposition _ candidate inValid crossing
  have inOrdered : candidate ∈ orderedEdges graph :=
    (mem_sortEdges_iff candidate (validEdges graph)).mpr inValid
  rw [decomposition] at inOrdered
  obtain ⟨invariant, -, -, processed⟩ := scan_spec ⟨initialForest n, []⟩ rfl before
  rcases List.mem_append.mp inOrdered with inBefore | inAfter
  · exact (crossing ((invariant.equivalent_iff _ _).mpr (processed candidate inBefore))).elim
  · have sorted := pairwise_sortEdges (validEdges graph)
    rw [show sortEdges (validEdges graph) = before ++ edge :: after from decomposition] at sorted
    rcases List.mem_cons.mp inAfter with rfl | inAfter
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 candidate inAfter

/-- **Kruskal accepts light edges.** Let $G$ be a graph and let $e_1, \dots, e_m$ be its valid
edges sorted lexicographically by key (weight, then input ordinal). For a position $k$, let
$P_k$ be the partition of the vertices given by the union-find forest after Kruskal's scan,
started from the discrete forest, has processed $e_1, \dots, e_{k-1}$. If the endpoints of $e_k$
lie in different classes of $P_k$, then the weight of $e_k$ is at most the weight of every valid
edge of $G$ whose endpoints lie in different classes of $P_k$. -/
public theorem kruskal_light_edge {n : Nat} (graph : Graph n)
    (before : List (WeightedEdge n)) (edge : WeightedEdge n)
    (after : List (WeightedEdge n))
    (decomposition : orderedEdges graph = before ++ edge :: after)
    (separated :
      ¬Equivalent (scan ⟨initialForest n, []⟩ before).forest edge.source edge.target)
    (candidate : WeightedEdge n) (inValid : candidate ∈ validEdges graph)
    (crossing :
      ¬Equivalent (scan ⟨initialForest n, []⟩ before).forest
        candidate.source candidate.target) :
    edge.weight ≤ candidate.weight := by
  have keyBound := kruskal_greedy_cut_property graph before edge after decomposition
    separated candidate inValid crossing
  simp only [WeightedEdge.key, KeyLE] at keyBound
  omega

/-- **Kruskal's output is a spanning forest.** For every graph $G$, the edge list returned by
Kruskal's algorithm on $G$ is a spanning forest of $G$: every edge in it is a valid edge of $G$,
it is acyclic, and it connects the two endpoints of every valid edge of $G$. -/
public theorem kruskal_isSpanningForest {n : Nat} (graph : Graph n) :
    IsSpanningForest graph (kruskal graph) :=
  ⟨fun _ => kruskal_edge_mem_valid graph, kruskal_acyclic graph, kruskal_spans graph⟩

/-- **Kruskal's output is a sorted spanning forest.** For every graph $G$, the edge list returned
by Kruskal's algorithm on $G$ is a spanning forest of $G$ (its edges are valid edges of $G$, it
is acyclic, and it connects the endpoints of every valid edge of $G$), and whenever an edge $e$
comes before an edge $f$ in it, the key (weight, input ordinal) of $e$ is lexicographically at
most that of $f$. -/
public theorem kruskal_isOrderedSpanningForest {n : Nat} (graph : Graph n) :
    IsOrderedSpanningForest graph (kruskal graph) :=
  ⟨kruskal_isSpanningForest graph, kruskal_pairwise_key_le graph⟩

/-! ## Minimum-weight certificate

The private exchange proof operates on input occurrences. Deleting an edge breaks its
forest path, and replacing a cut edge by the next accepted edge preserves connectivity.
A spanning completion containing the scan's accepted edges never gains total weight.
At the end, acyclicity forces the completion to have precisely the accepted occurrences.
-/

private theorem connectedRev_equivalence {n : Nat} (edges : List (WeightedEdge n)) :
    Equivalence (ConnectedRev edges) := by
  rw [show ConnectedRev edges = Equivalent (partitionRev edges) from funext₂ fun left right =>
    propext (partitionRev_equivalent_iff_connectedRev edges left right).symm]
  exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private theorem connectedRev_mem {n : Nat} (edges : List (WeightedEdge n))
    (edge : WeightedEdge n) (h : edge ∈ edges) :
    ConnectedRev edges edge.source edge.target := by
  induction edges with
  | nil => simp at h
  | cons first rest ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (Or.inl ⟨connectedRev_refl _ _, connectedRev_refl _ _⟩)
      · exact Or.inl (ih h)

private theorem connectedRev_le {n : Nat} (edges : List (WeightedEdge n))
    (relation : Fin n → Fin n → Prop) (equivalence : Equivalence relation)
    (contains : ∀ edge ∈ edges, relation edge.source edge.target)
    {left right : Fin n} (connected : ConnectedRev edges left right) :
    relation left right := by
  induction edges generalizing left right with
  | nil => exact connected ▸ equivalence.refl left
  | cons edge rest ih =>
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp contains
      rcases connected with h | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ih tail h
      · exact equivalence.trans (ih tail hl)
          (equivalence.trans head (equivalence.symm (ih tail hr)))
      · exact equivalence.trans (ih tail hl)
          (equivalence.trans (equivalence.symm head) (equivalence.symm (ih tail hr)))

private theorem connectedRev_mono {n : Nat} {first second : List (WeightedEdge n)}
    (subset : first ⊆ second) {left right : Fin n}
    (connected : ConnectedRev first left right) : ConnectedRev second left right :=
  connectedRev_le first (ConnectedRev second) (connectedRev_equivalence second)
    (fun edge h => connectedRev_mem second edge (subset h)) connected

private theorem connectedRev_perm {n : Nat} {first second : List (WeightedEdge n)}
    (permutation : first.Perm second) (left right : Fin n) :
    ConnectedRev first left right ↔ ConnectedRev second left right :=
  ⟨connectedRev_mono permutation.subset, connectedRev_mono permutation.symm.subset⟩

private theorem acyclicRev_perm {n : Nat} {first second : List (WeightedEdge n)}
    (permutation : first.Perm second) : AcyclicRev first ↔ AcyclicRev second := by
  induction permutation with
  | nil => rfl
  | cons edge permutation ih => simp only [AcyclicRev, connectedRev_perm permutation, ih]
  | swap first second edges =>
      have equivalence := connectedRev_equivalence edges
      simp only [AcyclicRev, ConnectedRev]
      grind only [equivalence.refl, equivalence.symm, equivalence.trans]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem acyclicRev_nodup {n : Nat} {edges : List (WeightedEdge n)}
    (acyclic : AcyclicRev edges) : edges.Nodup := by
  induction edges with
  | nil => exact List.nodup_nil
  | cons edge rest ih =>
      exact List.nodup_cons.mpr
        ⟨fun h => acyclic.1 (connectedRev_mem rest edge h), ih acyclic.2⟩

private theorem acyclicRev_erase {n : Nat} {edges : List (WeightedEdge n)}
    (acyclic : AcyclicRev edges) (edge : WeightedEdge n) (member : edge ∈ edges) :
    ¬ConnectedRev (edges.erase edge) edge.source edge.target ∧ AcyclicRev (edges.erase edge) :=
  (acyclicRev_perm (List.perm_cons_erase member)).mp acyclic

private theorem connectedRev_cut_edge {n : Nat} (edges : List (WeightedEdge n))
    (relation : Fin n → Fin n → Prop) (equivalence : Equivalence relation)
    (acyclic : AcyclicRev edges) {left right : Fin n}
    (connected : ConnectedRev edges left right) (crossing : ¬relation left right) :
    ∃ edge ∈ edges, ¬relation edge.source edge.target ∧
      ¬ConnectedRev (edges.erase edge) left right := by
  induction hlength : edges.length using Nat.strong_induction_on generalizing edges with
  | ind length ih =>
  subst hlength
  by_contra! survives
  obtain ⟨first, member, cut⟩ : ∃ edge ∈ edges, ¬relation edge.source edge.target := by
    by_contra! inside
    exact crossing (connectedRev_le edges relation equivalence inside connected)
  obtain ⟨separated, acyclic'⟩ := acyclicRev_erase acyclic first member
  have connected' := survives first member cut
  obtain ⟨second, member', cut', broken⟩ := ih _ (by grind) _ acyclic'
    connected' rfl
  have different : first ≠ second := by
    rintro rfl
    exact (acyclicRev_nodup acyclic).not_mem_erase member'
  have reconnected := (connectedRev_perm ((List.perm_cons_erase member).erase second) _ _).mp
    (survives second (List.mem_of_mem_erase member') cut')
  rw [List.erase_cons_tail (by simpa using different)] at reconnected
  have equivalence := connectedRev_equivalence (edges.erase first)
  have monotone : ∀ u v, ConnectedRev ((edges.erase first).erase second) u v →
      ConnectedRev (edges.erase first) u v := fun _ _ => connectedRev_mono List.erase_subset
  simp only [ConnectedRev] at reconnected
  grind only [equivalence.symm, equivalence.trans]

private theorem connectedRev_exchange_iff {n : Nat} (edges : List (WeightedEdge n))
    (oldEdge newEdge : WeightedEdge n) (member : oldEdge ∈ edges)
    (connected : ConnectedRev edges newEdge.source newEdge.target)
    (broken : ¬ConnectedRev (edges.erase oldEdge) newEdge.source newEdge.target)
    (left right : Fin n) :
    ConnectedRev (newEdge :: edges.erase oldEdge) left right ↔
      ConnectedRev edges left right := by
  have equivalence := connectedRev_equivalence (edges.erase oldEdge)
  have oldConnected : ConnectedRev (newEdge :: edges.erase oldEdge)
      oldEdge.source oldEdge.target := by
    have h := (connectedRev_perm (List.perm_cons_erase member) _ _).mp connected
    simp only [ConnectedRev] at h ⊢
    grind only [equivalence.symm]
  constructor
  · exact connectedRev_le _ _ (connectedRev_equivalence edges) (List.forall_mem_cons.mpr
      ⟨connected, fun edge h => connectedRev_mem edges edge (List.erase_subset h)⟩)
  · refine connectedRev_le _ _ (connectedRev_equivalence _) fun edge h => ?_
    by_cases same : edge = oldEdge
    · exact same ▸ oldConnected
    · exact Or.inl (connectedRev_mem _ edge ((List.mem_erase_of_ne same).mpr h))

private theorem spanningForest_exchange {n : Nat} (graph : Graph n)
    (edges accepted : List (WeightedEdge n))
    (forest : IsSpanningForest graph edges.reverse) (contains : accepted ⊆ edges)
    (newEdge : WeightedEdge n) (valid : newEdge ∈ validEdges graph)
    (crossing : ¬ConnectedRev accepted newEdge.source newEdge.target)
    (light : ∀ edge ∈ validEdges graph,
      ¬ConnectedRev accepted edge.source edge.target → newEdge.weight ≤ edge.weight) :
    ∃ completion : List (WeightedEdge n), IsSpanningForest graph completion.reverse ∧
      newEdge :: accepted ⊆ completion ∧ totalWeight completion ≤ totalWeight edges := by
  obtain ⟨valids, acyclic, spans⟩ := forest
  simp only [Acyclic, Spans, Connected, List.reverse_reverse, List.mem_reverse] at *
  have connected := spans newEdge valid
  obtain ⟨oldEdge, member, cut, broken⟩ := connectedRev_cut_edge edges
    (ConnectedRev accepted) (connectedRev_equivalence accepted) acyclic connected crossing
  refine ⟨newEdge :: edges.erase oldEdge, ⟨?_, ?_, ?_⟩, List.cons_subset.mpr
    ⟨List.mem_cons_self, fun edge h => List.mem_cons_of_mem newEdge
      ((List.mem_erase_of_ne ?_).mpr (contains h))⟩, ?_⟩
  · simpa [or_imp, forall_and, valid] using fun edge h => valids edge (List.erase_subset h)
  · rw [Acyclic, List.reverse_reverse]
    exact ⟨broken, (acyclicRev_erase acyclic oldEdge member).2⟩
  · intro edge h
    simp only [Connected, List.reverse_reverse]
    exact (connectedRev_exchange_iff edges oldEdge newEdge member connected broken _ _).mpr
      (spans edge h)
  · exact fun same => cut (same ▸ connectedRev_mem accepted edge h)
  · have lower := light oldEdge (valids oldEdge member) cut
    have oldWeight := ((List.perm_cons_erase member).map WeightedEdge.weight).sum_eq
    simp only [totalWeight, List.map_cons, List.sum_cons] at oldWeight ⊢
    omega

private theorem scan_append {n : Nat} (state : State n)
    (first second : List (WeightedEdge n)) :
    scan state (first ++ second) = scan (scan state first) second := by
  induction first generalizing state with
  | nil => rfl
  | cons edge rest ih => exact ih (state.step edge)

private theorem scan_completion {n : Nat} (graph : Graph n)
    (before rest : List (WeightedEdge n))
    (decomposition : orderedEdges graph = before ++ rest)
    (edges : List (WeightedEdge n)) (forest : IsSpanningForest graph edges.reverse)
    (contains : (scan ⟨initialForest n, []⟩ before).chosenRev ⊆ edges) :
    ∃ completion : List (WeightedEdge n), IsSpanningForest graph completion.reverse ∧
      (scan ⟨initialForest n, []⟩ (orderedEdges graph)).chosenRev ⊆ completion ∧
      totalWeight completion ≤ totalWeight edges := by
  induction rest generalizing before edges with
  | nil => exact ⟨edges, forest, by simpa [decomposition] using contains, le_rfl⟩
  | cons edge rest ih =>
      have next : orderedEdges graph = (before ++ [edge]) ++ rest := by simpa using decomposition
      have prefixState : scan ⟨initialForest n, []⟩ (before ++ [edge]) =
          (scan ⟨initialForest n, []⟩ before).step edge := by simp only [scan_append, scan]
      by_cases same : Equivalent (scan ⟨initialForest n, []⟩ before).forest
          edge.source edge.target
      · exact ih _ next edges forest (by simpa [prefixState, State.step, same] using contains)
      · have invariant := (scan_spec ⟨initialForest n, []⟩ rfl before).1
        obtain ⟨updated, updatedForest, updatedContains, bound⟩ := spanningForest_exchange graph
          edges _ forest contains edge
          ((mem_sortEdges_iff edge _).mp (decomposition ▸ by simp : edge ∈ orderedEdges graph))
          ((invariant.equivalent_iff _ _).not.mp same) fun candidate member cut =>
            kruskal_light_edge graph before edge rest decomposition same candidate member
              ((invariant.equivalent_iff _ _).not.mpr cut)
        obtain ⟨completion, certificate, inclusion, smaller⟩ := ih _ next updated updatedForest
          (by simpa [prefixState, State.step, same] using updatedContains)
        exact ⟨completion, certificate, inclusion, smaller.trans bound⟩

private theorem spanningForest_contains_perm {n : Nat} (graph : Graph n)
    (accepted edges : List (WeightedEdge n))
    (acceptedForest : IsSpanningForest graph accepted.reverse)
    (forest : IsSpanningForest graph edges.reverse) (contains : accepted ⊆ edges) :
    accepted.Perm edges := by
  obtain ⟨-, acceptedAcyclic, spans⟩ := acceptedForest
  obtain ⟨valids, acyclic, -⟩ := forest
  simp only [Acyclic, Spans, Connected, List.reverse_reverse, List.mem_reverse] at *
  refine (List.subperm_of_subset (acyclicRev_nodup acceptedAcyclic) contains).antisymm
    (List.subperm_of_subset (acyclicRev_nodup acyclic) fun edge member => ?_)
  by_contra missing
  exact (acyclicRev_erase acyclic edge member).1 (connectedRev_mono (fun candidate h =>
    (List.mem_erase_of_ne (by rintro rfl; exact missing h)).mpr (contains h))
    (spans edge (valids edge member)))

/-- **Kruskal's algorithm gives a minimum spanning forest.** Let $G$ be a graph with
natural-number edge weights, and let $F$ be any spanning forest of $G$: a list of valid edges of
$G$ that is acyclic and connects the endpoints of every valid edge of $G$. Then the total weight
of the edge list returned by Kruskal's algorithm on $G$ is at most the total weight of $F$.

Total weights count parallel edge occurrences separately, and $G$ need not be connected.

Source: CLRS, fourth edition, §21.2, cut-exchange argument. -/
public theorem kruskal_minimal {n : Nat} (graph : Graph n)
    (edges : List (WeightedEdge n)) (forest : IsSpanningForest graph edges) :
    totalWeight (kruskal graph) ≤ totalWeight edges := by
  obtain ⟨completion, certificate, contains, bound⟩ :=
    scan_completion graph [] (orderedEdges graph) rfl edges.reverse (by simpa using forest)
      (by simp [scan])
  have permutation := spanningForest_contains_perm graph _ completion
    (kruskal_isSpanningForest graph) certificate contains
  have equality := (permutation.map WeightedEdge.weight).sum_eq
  simp only [kruskal, totalWeight, List.map_reverse, List.sum_reverse] at *
  omega

private theorem scan_filter_outside {n : Nat} (P : WeightedEdge n → Bool)
    (state : State n) (edges : List (WeightedEdge n))
    (outside : ∀ e ∈ edges, ¬ P e) :
    (scan state edges).chosenRev.filter P = state.chosenRev.filter P := by
  induction edges generalizing state with
  | nil => rfl
  | cons e es ih =>
    rw [scan, ih _ (fun f hf => outside f (List.mem_cons_of_mem _ hf))]
    have := outside e List.mem_cons_self
    unfold State.step
    split <;> simp_all

private theorem scan_filter_downward {n : Nat} (P : WeightedEdge n → Bool)
    (state : State n) (edges : List (WeightedEdge n))
    (down : edges.Pairwise fun a b => P b → P a) :
    (scan state edges).chosenRev.filter P =
      (scan state (edges.filter P)).chosenRev.filter P := by
  induction edges generalizing state with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he, htail⟩ := List.pairwise_cons.mp down
    by_cases hp : P e
    · rw [List.filter_cons_of_pos hp, scan, scan]
      exact ih _ htail
    · have ho : ∀ f ∈ e :: es, ¬ P f :=
        List.forall_mem_cons.mpr ⟨hp, fun f hf hPf => hp (he f hf hPf)⟩
      rw [scan_filter_outside P state _ ho, List.filter_eq_nil_iff.mpr ho, scan]

/-- The simple graph obtained by forgetting edge labels and excluding loops. -/
public def edgeListGraph {n : Nat} (edges : List (WeightedEdge n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ e ∈ edges,
    (u = e.source ∧ v = e.target) ∨ (u = e.target ∧ v = e.source)
  symm := ⟨by
    rintro u v ⟨hne, e, he, hu | hu⟩
    · exact ⟨hne.symm, e, he, Or.inr ⟨hu.2, hu.1⟩⟩
    · exact ⟨hne.symm, e, he, Or.inl ⟨hu.2, hu.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem edgeListGraph_cons {n : Nat} (e : WeightedEdge n)
    (edges : List (WeightedEdge n)) :
    edgeListGraph (e :: edges) = edgeListGraph edges ⊔ SimpleGraph.edge e.source e.target := by
  ext u v
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  simp only [edgeListGraph, List.mem_cons]
  grind

private theorem connectedRev_iff_reachable_edgeListGraph {n : Nat}
    (edges : List (WeightedEdge n)) (u v : Fin n) :
    ConnectedRev edges u v ↔ (edgeListGraph edges).Reachable u v := by
  refine ⟨connectedRev_le edges _ ⟨fun _ => .rfl, fun h => h.symm, fun h k => h.trans k⟩ ?_, ?_⟩
  · intro e he
    by_cases h : e.source = e.target
    · exact h ▸ SimpleGraph.Reachable.rfl
    · exact (show (edgeListGraph edges).Adj e.source e.target from
        ⟨h, e, he, Or.inl ⟨rfl, rfl⟩⟩).reachable
  · rintro ⟨w⟩
    induction w with
    | nil => exact connectedRev_refl edges _
    | cons hab rest ih =>
      obtain ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
      · exact (connectedRev_equivalence edges).trans (connectedRev_mem edges e he) ih
      · exact (connectedRev_equivalence edges).trans
          ((connectedRev_equivalence edges).symm (connectedRev_mem edges e he)) ih

/-- Edge-list connectivity agrees with reachability in the associated simple graph. -/
public theorem connected_iff_reachable_edgeListGraph {n : Nat}
    (edges : List (WeightedEdge n)) (u v : Fin n) :
    Connected edges u v ↔ (edgeListGraph edges).Reachable u v :=
  (connectedRev_perm (List.reverse_perm edges) u v).trans
    (connectedRev_iff_reachable_edgeListGraph _ _ _)

private theorem isAcyclic_edgeListGraph_of_acyclicRev {n : Nat} {edges : List (WeightedEdge n)}
    (h : AcyclicRev edges) : (edgeListGraph edges).IsAcyclic := by
  induction edges with
  | nil =>
    rw [show edgeListGraph ([] : List (WeightedEdge n)) = ⊥ by ext; simp [edgeListGraph]]
    exact SimpleGraph.isAcyclic_bot
  | cons e es ih =>
    rw [edgeListGraph_cons]
    exact (ih h.2).sup_edge_of_not_reachable
      fun hr => h.1 ((connectedRev_iff_reachable_edgeListGraph _ _ _).mpr hr)

/-- The simple graph of Kruskal's selected list is acyclic. -/
public theorem kruskal_edgeListGraph_isAcyclic {n : Nat} (g : Graph n) :
    (edgeListGraph (kruskal g)).IsAcyclic :=
  isAcyclic_edgeListGraph_of_acyclicRev
    ((acyclicRev_perm (List.reverse_perm (l := kruskal g))).mp (kruskal_acyclic g))

/-- An accepted edge cannot be a loop: its endpoints were in different components when
it was accepted. -/
public theorem kruskal_noLoop {n : Nat} (g : Graph n) {e : WeightedEdge n}
    (he : e ∈ kruskal g) : e.source ≠ e.target := by
  intro h
  refine (acyclicRev_erase (kruskal_acyclic g) e (List.mem_reverse.mpr he)).1 ?_
  rw [h]
  exact connectedRev_refl _ _

private def nonLoop {n : Nat} (e : WeightedEdge n) : Bool := decide (e.source ≠ e.target)

private theorem scan_filter_nonLoop {n : Nat} (s : State n) (edges : List (WeightedEdge n)) :
    scan s (edges.filter nonLoop) = scan s edges := by
  induction edges generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.source = e.target
    · have : s.step e = s := ite_eq_left (by rw [h]; rfl)
      simp [nonLoop, h, scan, this, ih]
    · simp [nonLoop, h, scan, ← ih]

private theorem edgeListGraph_filter_nonLoop {n : Nat} (edges : List (WeightedEdge n)) :
    edgeListGraph (edges.filter nonLoop) = edgeListGraph edges := by
  ext u v
  simp only [edgeListGraph, List.mem_filter, nonLoop, decide_eq_true_eq]
  grind

/-- If `P` is downward closed on valid nonloop edges in lexicographic order by weight and
input position, two vertices are joined by `P`-edges in Kruskal's output exactly when they
are joined by valid input `P`-edges. Self-loops may have either value of `P`. -/
public theorem kruskal_connected_filter_nonloops_iff {n : Nat} (g : Graph n)
    (P : WeightedEdge n → Bool)
    (down : ∀ a ∈ validEdges g, a.source ≠ a.target →
      ∀ b ∈ validEdges g, b.source ≠ b.target → KeyLE a.key b.key → P b → P a)
    (u v : Fin n) :
    Connected ((kruskal g).filter P) u v ↔ Connected ((validEdges g).filter P) u v := by
  let state : State n := ⟨initialForest n, []⟩
  let ordered := (orderedEdges g).filter nonLoop
  have hdown : ordered.Pairwise fun a b => P b → P a := by
    refine List.Pairwise.imp_of_mem ?_ ((pairwise_sortEdges (validEdges g)).filter nonLoop)
    intro a b ha hb hab hp
    obtain ⟨ha, hna⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hnb⟩ := List.mem_filter.mp hb
    exact down a ((mem_sortEdges_iff _ _).mp ha) (of_decide_eq_true hna)
      b ((mem_sortEdges_iff _ _).mp hb) (of_decide_eq_true hnb) hab hp
  have hw : (scan state (orderedEdges g)).chosenRev.filter P =
      (scan state (ordered.filter P)).chosenRev := by
    rw [← scan_filter_nonLoop state (orderedEdges g), scan_filter_downward P state ordered hdown]
    obtain ⟨picked, hsub, hchosen⟩ := scan_decompose state (ordered.filter P)
    refine List.filter_eq_self.mpr fun e he => ?_
    exact (List.mem_filter.mp (hsub.mem (by simpa [hchosen, state] using he))).2
  constructor
  · refine connectedRev_mono fun e he => ?_
    simp only [List.mem_reverse, List.mem_filter] at he ⊢
    exact ⟨kruskal_edge_mem_valid g he.1, he.2⟩
  · intro hc
    rw [connected_iff_reachable_edgeListGraph, ← edgeListGraph_filter_nonLoop,
      ← connected_iff_reachable_edgeListGraph] at hc
    change ConnectedRev (((scan state (orderedEdges g)).chosenRev.reverse.filter P).reverse) u v
    rw [List.filter_reverse, List.reverse_reverse, hw]
    refine connectedRev_le _ _ (connectedRev_equivalence _) (fun e he => ?_) hc
    simp only [List.mem_reverse, List.mem_filter] at he
    exact (scan_spec state rfl (ordered.filter P)).2.2.2 e
      (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(mem_sortEdges_iff _ _).mpr he.1.1, he.2⟩, he.1.2⟩)

/-! ### Single-edge exchanges of spanning forests -/

/-- **Union-find tests connectivity of an arbitrary edge list.** Merging the endpoints
from an initially discrete partition identifies two vertices exactly when the input list
connects them. This does not require acyclicity or sorted edges.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for connectivity
after deletion in cut queries. This computational bridge uses the existing union-find API. -/
public theorem fold_union_iff_connected {n : Nat} (T : List (WeightedEdge n)) (u v : Fin n) :
    Equivalent (T.reverse.foldr (fun e uf => union uf e.source e.target) (initialForest n)) u v ↔
      Connected T u v := by
  have eq (L : List (WeightedEdge n)) :
      L.foldr (fun e uf => union uf e.source e.target) (initialForest n) = partitionRev L := by
    induction L with
    | nil => rfl
    | cons e L ih => simp only [List.foldr_cons, partitionRev, ih]
  rw [eq]; exact partitionRev_equivalent_iff_connectedRev _ _ _

/-- **Connectivity decision for finite edge records.** Test whether two vertices belong
to the same component by comparing union-find representatives.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for fundamental
cut queries; this instance implements the connectivity test used here. -/
public instance decidableConnected {n : Nat} (T : List (WeightedEdge n)) (u v : Fin n) :
    Decidable (Connected T u v) := decidable_of_iff _ (fold_union_iff_connected T u v)

private theorem acyclic_as_rev {n : Nat} {T : List (WeightedEdge n)} (h : Acyclic T) :
    AcyclicRev T := (acyclicRev_perm (List.reverse_perm _)).mp h

private theorem conn_as_rev {n : Nat} (T : List (WeightedEdge n)) (u v : Fin n) :
    Connected T u v ↔ ConnectedRev T u v := connectedRev_perm (List.reverse_perm _) u v

/-- **Deleting a forest edge separates its endpoints.** The remaining list contains no
other copy of the deleted record and cannot join its endpoints, even through parallel
input edges. Edge identity here includes the input ordinal.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for the fundamental
cut induced by a tree edge. The statement applies componentwise to edge-list forests. -/
public theorem Acyclic.separates_erase {n : Nat} {T : List (WeightedEdge n)} (h : Acyclic T)
    {f : WeightedEdge n} (hf : f ∈ T) :
    f ∉ T.erase f ∧ ¬Connected (T.erase f) f.source f.target := by
  have hr := acyclic_as_rev h
  exact ⟨(acyclicRev_nodup hr).not_mem_erase, fun hc =>
    (acyclicRev_erase hr f hf).1 ((conn_as_rev _ _ _).mp hc)⟩

/-- **Spanning-forest exchange test.** Removing a selected edge `f` and inserting a valid
edge `e` again gives a spanning forest exactly when the endpoints of `e` lie in different
components after the removal. This tests a proposed replacement without using its weight.

Source: Pettie, [§1.1, pp. 2–3](https://arxiv.org/pdf/1407.1910v1#page=2), for fundamental
paths and cuts; the record-level test also distinguishes parallel inputs. -/
public theorem IsSpanningForest.exchange_iff {n : Nat} {g : Graph n}
    {T : List (WeightedEdge n)} (h : IsSpanningForest g T) {f e : WeightedEdge n}
    (hf : f ∈ T) (he : e ∈ validEdges g) :
    IsSpanningForest g (e :: T.erase f) ↔ ¬Connected (T.erase f) e.source e.target := by
  have ht := acyclic_as_rev h.2.1
  refine ⟨fun hh hc => (acyclic_as_rev hh.2.1).1 ((conn_as_rev _ _ _).mp hc), fun sep => ?_⟩
  have broken := (conn_as_rev _ _ _).not.mp sep
  have conn := (conn_as_rev _ _ _).mp (h.2.2 e he)
  exact ⟨List.forall_mem_cons.mpr ⟨he, fun a ha => h.1 a (List.erase_subset ha)⟩,
    (acyclicRev_perm (List.reverse_perm _)).mpr ⟨broken, (acyclicRev_erase ht f hf).2⟩,
    fun a ha => (conn_as_rev _ _ _).mpr ((connectedRev_exchange_iff T f e hf conn broken _ _).mpr
      ((conn_as_rev _ _ _).mp (h.2.2 a ha)))⟩

/-- **Two-sided exchange of spanning forests.** For a selected edge `e` of `T` absent
from `U`, some edge of `U` absent from `T` can be exchanged with `e` in both forests at
once. Equivalently each removed edge separates the endpoints of the other one.

Source: Pettie, [§1.1, p. 2](https://arxiv.org/pdf/1407.1910v1#page=2), for fundamental
paths and cuts. The two-sided exchange statement is derived here. -/
public theorem IsSpanningForest.exists_symmetric_exchange {n : Nat} {g : Graph n}
    {T U : List (WeightedEdge n)} (ht : IsSpanningForest g T) (hu : IsSpanningForest g U)
    {e : WeightedEdge n} (het : e ∈ T) (heu : e ∉ U) :
    ∃ f ∈ U, f ∉ T ∧ ¬Connected (U.erase f) e.source e.target ∧
      ¬Connected (T.erase e) f.source f.target := by
  have broken := (ht.2.1.separates_erase het).2
  obtain ⟨f, hf, cut, path⟩ := connectedRev_cut_edge U _ (connectedRev_equivalence (T.erase e))
    (acyclic_as_rev hu.2.1) ((conn_as_rev _ _ _).mp (hu.2.2 e (ht.1 e het)))
    (fun hc => broken ((conn_as_rev _ _ _).mpr hc))
  have ne : f ≠ e := fun eq => heu (eq ▸ hf)
  exact ⟨f, hf, fun hm => cut (connectedRev_mem _ f ((List.mem_erase_of_ne ne).mpr hm)),
    fun hc => path ((conn_as_rev _ _ _).mp hc), fun hc => cut ((conn_as_rev _ _ _).mp hc)⟩

/-- **A nontrivial forest path contains a separating edge.** If two different vertices
are connected in an acyclic edge list, some edge in the list disconnects them on deletion.

Source: Pettie, [§1.1, p. 2](https://arxiv.org/pdf/1407.1910v1#page=2), for the fundamental
path connecting the endpoints of an edge. -/
public theorem Acyclic.exists_separating_edge {n : Nat} {T : List (WeightedEdge n)} (h : Acyclic T)
    {u v : Fin n} (hc : Connected T u v) (hn : u ≠ v) :
    ∃ f ∈ T, ¬Connected (T.erase f) u v := by
  obtain ⟨f, hf, _, hb⟩ := connectedRev_cut_edge T (· = ·) ⟨Eq.refl, Eq.symm, Eq.trans⟩
    (acyclic_as_rev h) ((conn_as_rev _ _ _).mp hc) hn
  exact ⟨f, hf, fun h' => hb ((conn_as_rev _ _ _).mp h')⟩

end Cslib.Algorithms.Lean.Kruskal
