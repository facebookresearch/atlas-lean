/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Certified augmenting-path maximum flow

This module implements a finite integral maximum-flow reference algorithm on
`Fin n`. It calls the landed executable breadth-first search on the transposed
residual graph, then reconstructs a shortest path by following residual edges
whose distance to the sink decreases by one. The outer loop stops immediately
when no augmenting path remains.

Each iteration augments by the minimum residual capacity on a shortest path,
as in Edmonds and Karp, *Theoretical Improvements in Algorithmic Efficiency
for Network Flow Problems* (1972). For distinct source and sink, integrality
implies that a successful iteration raises the flow value by at least one, so
the algorithm performs at most one more search than the total capacity leaving
the source. Equal endpoints return the zero flow before fuel is computed. Its `Flow`
representation is a nested persistent closure: after `i` augmentations, one
lookup traverses up to `i` earlier closures and their paths, each of length at
most `V`. Under unit-cost natural/integer arithmetic, constant-time evaluation
of the input capacity function, and the expected hash-map cost model, a
residual adjacency-list computation costs
`O((i + 1) * V^2)`. BFS on the on-demand transposed residual graph costs
conservatively `O((i + 1) * V^4)`, while distance-descent reconstruction and
the bottleneck scan cost `O((i + 1) * V^3)`. Thus, for source capacity `C`, a
conservative implementation-level account is
`O(∑ i ∈ [0, C], (i + 1) * V^4)`, hence
`O((C + 1)^2 * V^4)`. This informal bound is not a mechanically verified cost
theorem. The implementation does not claim the textbook `O(V E^2)`
Edmonds-Karp bound.

Flows are integer-valued skew-symmetric matrices. The upper bound
`flow u v ≤ capacity u v`, together with skew symmetry and the reverse
upper bound, supplies both directed capacity bounds. Parallel arcs are
represented by adding their capacities in the matrix.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EdmondsKarp

open DirectedAdjacency
open BreadthFirstSearch
open scoped BigOperators

/-- **Flow.** A flow on $n$ vertices, labelled $0, \dots, n-1$, is an integer matrix: it assigns
an integer $f(u, v)$ to each ordered pair of vertices $(u, v)$.

No condition is imposed here; skew symmetry, capacity bounds and conservation are required by
feasibility. -/
abbrev Flow (n : Nat) := Fin n → Fin n → Int

/-- **Flow value.** For a flow $f$ on $n$ vertices and a vertex $s$, the value of $f$ at $s$ is
the net flow leaving $s$, namely the integer $\sum_v f(s, v)$, where $v$ runs over all vertices. -/
def flowValue {n : Nat} (source : Fin n) (flow : Flow n) : Int :=
  ∑ target, flow source target

/-- **Feasible flow.** Let $c$ be a capacity function assigning a natural number $c(u, v)$ to
each ordered pair of vertices, and let $s$ and $t$ be vertices. A flow $f$ is feasible for $c$,
$s$ and $t$ when it is skew symmetric, $f(u, v) = -f(v, u)$ for all $u$ and $v$; it respects
the capacities, $f(u, v) \le c(u, v)$ for all $u$ and $v$; and it is conserved: for every vertex
$v$ other than $s$ and $t$, the net flow $\sum_w f(v, w)$ leaving $v$ is $0$. -/
def IsFeasible {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) (flow : Flow n) : Prop :=
  (∀ u v, flow u v = -flow v u) ∧
  (∀ u v, flow u v ≤ (capacity u v : Int)) ∧
  ∀ v, v ≠ source → v ≠ sink → flowValue v flow = 0

/-- **Zero flow.** The zero flow on the vertices $\{0, \dots, n - 1\}$ is the integer-valued matrix
$f$ with $f(u, v) = 0$ for all vertices $u$ and $v$. -/
def zeroFlow (n : Nat) : Flow n := fun _ _ => 0

/-- **The zero flow is feasible.** For every capacity matrix $c$ with natural-number entries on the
vertices $\{0, \dots, n - 1\}$ and all vertices $s$ and $t$, the zero flow is feasible for $c$ with
source $s$ and sink $t$. -/
theorem zeroFlow_feasible {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) : IsFeasible capacity source sink (zeroFlow n) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flowValue, zeroFlow]

/-- **Two-sided capacity bounds for a feasible flow.** Let $c$ be a capacity matrix with
natural-number entries on the vertices $\{0, \dots, n-1\}$, let $s$ and $t$ be vertices,
and let $f$ be a flow that is feasible for $c$, $s$, $t$. Then for all vertices $u$ and
$v$, we have $-c(v, u) \le f(u, v) \le c(u, v)$.

The lower bound follows from skew symmetry and the upper bound on the reverse entry. -/
theorem IsFeasible.capacity_bounds {n : Nat}
    {capacity : Fin n → Fin n → Nat} {source sink : Fin n}
    {flow : Flow n} (feasible : IsFeasible capacity source sink flow)
    (u v : Fin n) :
    -(capacity v u : Int) ≤ flow u v ∧ flow u v ≤ (capacity u v : Int) :=
  ⟨(neg_le_neg (feasible.2.1 v u)).trans_eq (feasible.1 u v).symm, feasible.2.1 u v⟩

/-- **Residual graph.** Let $c$ be a capacity matrix assigning a natural number $c(u, v)$ to each
ordered pair of vertices among $0, \dots, n - 1$, and let $f$ be a flow on these vertices. The
residual graph of $c$ and $f$ is the directed adjacency graph whose vertices $0, \dots, n - 1$ are
enumerated in increasing order and in which the adjacency list of $u$ consists of the vertices $v$
with $f(u, v) < c(u, v)$, that is, with positive residual capacity $c(u, v) - f(u, v)$, in
increasing order. -/
def residualGraph {n : Nat} (capacity : Fin n → Fin n → Nat)
    (flow : Flow n) : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency u := (List.finRange n).filter fun v => decide (flow u v < capacity u v)

/-- **Edges of the residual graph.** Let $c$ be a capacity matrix with natural-number entries and
$f$ an integer matrix (the flow) on the vertices $0, \dots, n - 1$. For all vertices $u$ and $v$,
the residual graph of $c$ and $f$ has an edge from $u$ to $v$ if and only if
$f(u, v) < c(u, v)$. -/
@[simp]
theorem residualGraph_edge_iff {n : Nat}
    (capacity : Fin n → Fin n → Nat) (flow : Flow n) (u v : Fin n) :
    (residualGraph capacity flow).Edge u v ↔ flow u v < (capacity u v : Int) := by
  simp [residualGraph, DirectedAdjacency.Edge]

/-- **Directed path.** In a directed graph $G$, a list $p$ of vertices is a path from $s$ to $t$
when it is nonempty, its first entry is $s$, its last entry is $t$, every pair of consecutive
entries $u, v$ forms a directed edge of $G$ from $u$ to $v$, and no vertex occurs twice in $p$. -/
def IsPath {V : Type*} (graph : DirectedAdjacency V)
    (source sink : V) (path : List V) : Prop :=
  path.IsChainFromTo graph.Edge source sink ∧ path.Nodup

private theorem shortest_chain_nodup {V : Type*}
    (graph : DirectedAdjacency V) (source sink : V) (length : Nat)
    {path : List V} (chain : path.IsChainFromTo graph.Edge source sink)
    (pathLength : path.length = length + 1)
    (minimal : ∀ shorter, graph.Walk shorter source sink → length ≤ shorter) :
    path.Nodup := by
  by_contra duplicates
  obtain ⟨shorterPath, shorterChain, _⟩ := chain.exists_length_lt_of_not_nodup duplicates
  have := shorterChain.length_pos
  have := minimal (shorterPath.length - 1) (shorterChain.relatesInSteps (by omega))
  omega

/-- **Distance-guided path reconstruction.** Let $G$ be a directed graph with ordered adjacency
lists, $d$ a partial labelling of its vertices by natural numbers, $t$ a vertex, and $\equiv$ a
given Boolean test on pairs of vertices (not required to be equality). The reconstruction from
a vertex $u$ with $k$ steps left returns the one-element list $[u]$ when $k = 0$ and $u \equiv t$
holds, and fails when $k = 0$ and $u \equiv t$ fails. When $k \ge 1$, it takes the first
out-neighbour $w$ of $u$ in adjacency order with $d(w) = k - 1$; it fails if there is none, and
otherwise returns $u$ followed by the reconstruction from $w$ with $k - 1$ steps left, failing
if that fails. -/
def pathFromDistances {V : Type*} [BEq V]
    (graph : DirectedAdjacency V) (distance : V → Option Nat) (sink : V) :
    Nat → V → Option (List V)
  | 0, current => if current == sink then some [current] else none
  | remaining + 1, current =>
      match (graph.adjacency current).find? fun next => distance next == some remaining with
      | none => none
      | some next =>
          (pathFromDistances graph distance sink remaining next).map (current :: ·)

/-- **Soundness of distance-guided path reconstruction.** Let $G$ be a directed adjacency graph on
a type $V$ whose Boolean test $\equiv$ on pairs of vertices holds exactly for equal vertices, let
$d$ be a partial labelling of the vertices by natural numbers, let $t$ and $u$ be vertices, and let
$k$ be a natural number. If the distance-guided reconstruction for $G$, $d$ and $t$ from $u$ with
$k$ steps left succeeds and returns a list $p$, then $p$ is a walk from $u$ to $t$ in $G$ (it is
nonempty, its first entry is $u$, its last entry is $t$, and every pair of consecutive entries is
an edge of $G$) and $p$ has exactly $k + 1$ entries. -/
theorem pathFromDistances_sound {V : Type*} [BEq V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (distance : V → Option Nat) (sink : V)
    {remaining : Nat} {current : V} {path : List V}
    (result : pathFromDistances graph distance sink remaining current = some path) :
    path.IsChainFromTo graph.Edge current sink ∧ path.length = remaining + 1 := by
  induction remaining generalizing current path with
  | zero =>
      simp only [pathFromDistances, beq_iff_eq, Option.ite_none_right_eq_some,
        Option.some.injEq] at result
      obtain ⟨rfl, rfl⟩ := result
      simp
  | succ remaining induction =>
      simp only [pathFromDistances] at result
      split at result
      · contradiction
      · rename_i next nextResult
        obtain ⟨tail, tailResult, rfl⟩ := Option.map_eq_some_iff.mp result
        have tailSpec := induction tailResult
        exact ⟨tailSpec.1.cons (List.mem_of_find?_eq_some nextResult), by simp [tailSpec.2]⟩

private theorem pathFromDistances_present {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (sink : Fin n) {current : Fin n}
    {remaining : Nat}
    (distanceSpec : (bfs graph.transpose sink).distance current = some remaining) :
    ∃ path, pathFromDistances graph (bfs graph.transpose sink).distance sink
      remaining current = some path := by
  induction remaining generalizing current with
  | zero =>
      have shortest := (distance_eq_some_iff_shortest _ sink current 0).mp distanceSpec
      simp [pathFromDistances, DirectedAdjacency.walk_zero_iff.mp shortest.1]
  | succ remaining induction =>
      obtain ⟨walk, minimal⟩ := (distance_eq_some_iff_shortest _ sink current _).mp distanceSpec
      simp only [DirectedAdjacency.walk_transpose_iff] at walk minimal
      obtain ⟨next, edge, nextWalk⟩ := DirectedAdjacency.walk_succ_iff.mp walk
      have nextDistance : (bfs graph.transpose sink).distance next = some remaining := by
        refine (distance_eq_some_iff_shortest _ sink next remaining).mpr
          ⟨DirectedAdjacency.walk_transpose_iff.mpr nextWalk, fun shorter shorterWalk => ?_⟩
        have := minimal (shorter + 1) (DirectedAdjacency.walk_succ_iff.mpr
          ⟨next, edge, DirectedAdjacency.walk_transpose_iff.mp shorterWalk⟩)
        omega
      obtain ⟨found, foundResult⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
        (p := fun v => (bfs graph.transpose sink).distance v == some remaining)
        |>.mpr ⟨next, edge, by simp [nextDistance]⟩)
      obtain ⟨path, pathResult⟩ := induction (by simpa using List.find?_some foundResult)
      exact ⟨current :: path, by simp [pathFromDistances, foundResult, pathResult]⟩

/-- **Shortest path via breadth-first search.** Let $G$ be a finite directed graph on the vertices
$\{0, \dots, n - 1\}$ with ordered adjacency lists, and let $s$ be a source and $t$ a sink. Run
breadth-first search from $t$ in the reverse graph of $G$; it labels each vertex $v$ from which $t$
is reachable with the distance from $v$ to $t$ in $G$. If $s$ has no label, the search returns no
path. Otherwise, starting at $s$ with label $d$, take $d$ steps, each time moving to the first
out-neighbour (in adjacency order) whose label is one less than that of the current vertex. The
search returns the list of visited vertices, from $s$ to the last one, if every step succeeds and
the last vertex is $t$, and no path otherwise. -/
def shortestPath {n : Nat} (graph : DirectedAdjacency (Fin n))
    (source sink : Fin n) : Option (List (Fin n)) :=
  let search := bfs graph.transpose sink
  match search.distance source with
  | none => none
  | some distance => pathFromDistances graph search.distance sink distance source

/-- **Soundness of the shortest-path search.** Let $G$ be a finite directed graph on the vertices
$\{0, \dots, n - 1\}$ and let $s$ and $t$ be vertices. If the breadth-first shortest-path search in
$G$ from $s$ to $t$ returns a list $P$ of vertices, then $P$ is a directed path in $G$ from $s$ to
$t$ without repeated vertices, and breadth-first search in $G$ from $s$ assigns $t$ a distance $d$
such that $P$ has exactly $d + 1$ vertices. -/
theorem shortestPath_sound {n : Nat} {graph : DirectedAdjacency (Fin n)}
    {source sink : Fin n} {path : List (Fin n)}
    (result : shortestPath graph source sink = some path) :
    IsPath graph source sink path ∧
      ∃ distance, (bfs graph source).distance sink = some distance ∧
        path.length = distance + 1 := by
  simp only [shortestPath] at result
  split at result
  · contradiction
  · rename_i distance distanceSpec
    obtain ⟨chain, length⟩ := pathFromDistances_sound graph _ sink result
    have shortest := (distance_eq_some_iff_shortest _ sink source distance).mp distanceSpec
    simp only [DirectedAdjacency.walk_transpose_iff] at shortest
    exact ⟨⟨chain, shortest_chain_nodup graph source sink distance chain length shortest.2⟩,
      distance, (distance_eq_some_iff_shortest graph source sink distance).mpr shortest, length⟩

/-- **A shortest path has at most as many vertices as the graph.** Let $G$ be a finite directed
graph on the vertices $\{0, \dots, n - 1\}$ and let $s$ and $t$ be vertices. If the breadth-first
shortest-path search in $G$ from $s$ to $t$ returns a list $P$ of vertices, then $P$ has at most
$n$ entries. -/
theorem length_le_of_shortestPath {n : Nat} {graph : DirectedAdjacency (Fin n)}
    {source sink : Fin n} {path : List (Fin n)}
    (result : shortestPath graph source sink = some path) : path.length ≤ n := by
  simpa using (shortestPath_sound result).1.2.length_le_card

/-- **The shortest-path search succeeds exactly when the sink is reachable.** Let $G$ be a finite
directed graph on the vertices $\{0, \dots, n - 1\}$ and let $s$ and $t$ be vertices. The
breadth-first shortest-path search in $G$ from $s$ to $t$ returns some path if and only if $t$ is
reachable from $s$ in $G$ (every vertex counts as reachable from itself). -/
theorem shortestPath_present_iff_reachable {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (source sink : Fin n) :
    (∃ path, shortestPath graph source sink = some path) ↔ graph.Reachable source sink := by
  constructor
  · rintro ⟨path, result⟩
    obtain ⟨pathSpec, distance, -, pathLength⟩ := shortestPath_sound result
    exact reachable_iff_exists_walk.mpr ⟨distance, pathSpec.1.relatesInSteps pathLength⟩
  · intro reachable
    obtain ⟨distance, distanceSpec⟩ := (distance_present_iff_reachable graph.transpose sink
      source).mpr (DirectedAdjacency.reachable_transpose_iff.mpr reachable)
    simpa [shortestPath, distanceSpec] using pathFromDistances_present graph sink distanceSpec

/-- **The shortest-path search fails exactly when the sink is unreachable.** Let $G$ be a finite
directed graph on the vertices $\{0, \dots, n - 1\}$ and let $s$ and $t$ be vertices. The
breadth-first shortest-path search in $G$ from $s$ to $t$ returns no path if and only if $t$ is not
reachable from $s$ in $G$. -/
theorem shortestPath_eq_none_iff_not_reachable {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (source sink : Fin n) :
    shortestPath graph source sink = none ↔ ¬ graph.Reachable source sink := by
  rw [← shortestPath_present_iff_reachable]
  cases shortestPath graph source sink <;> simp

/-- **Edges of a path.** The edges of a list $v_0, v_1, \dots, v_k$ are the list of its
consecutive ordered pairs $(v_0, v_1), (v_1, v_2), \dots, (v_{k-1}, v_k)$, in this order; the
empty list and one-element lists have no edges. -/
def pathEdges {V : Type*} : List V → List (V × V)
  | [] | [_] => []
  | first :: second :: rest => (first, second) :: pathEdges (second :: rest)

private theorem pathEdges_cons {V : Type*} (first second : V) (rest : List V) :
    pathEdges (first :: second :: rest) =
      (first, second) :: pathEdges (second :: rest) := rfl

/-- **Number of edges of a path.** A list of vertices $v_0, \dots, v_k$ has $k$ consecutive pairs:
its list of edges has one entry fewer than the list itself, and the empty list has no edges. -/
theorem length_pathEdges {V : Type*} : ∀ path : List V, (pathEdges path).length = path.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: second :: rest => by
      rw [pathEdges_cons, List.length_cons, length_pathEdges (second :: rest)]
      simp

/-- **Residual capacity.** Let $c$ be a capacity matrix with natural-number entries and $f$ an
integer matrix (the flow) on the vertices $0, \dots, n - 1$. The residual capacity of an ordered
pair of vertices $(u, v)$ is the integer $c(u, v) - f(u, v)$. -/
def residualAmount {n : Nat} (capacity : Fin n → Fin n → Nat)
    (flow : Flow n) (source target : Fin n) : Int :=
  (capacity source target : Int) - flow source target

/-- **Bottleneck of a path.** Let $c$ be a capacity matrix with natural-number entries and $f$
an integer matrix (the flow) on the same vertices. The bottleneck of a list of vertices
$v_0, v_1, \dots, v_k$ with $k \ge 1$ is the integer
$\min_{i < k} \bigl(c(v_i, v_{i+1}) - f(v_i, v_{i+1})\bigr)$, the least residual capacity of a
consecutive pair; a list with at most one vertex has bottleneck $0$. -/
def pathBottleneck {n : Nat} (capacity : Fin n → Fin n → Nat)
    (flow : Flow n) : List (Fin n) → Int
  | [] | [_] => 0
  | first :: second :: [] => residualAmount capacity flow first second
  | first :: second :: third :: rest =>
      min (residualAmount capacity flow first second)
        (pathBottleneck capacity flow (second :: third :: rest))

/-- **Unit skew flow along an oriented edge.** For vertices $a$, $b$, $u$, $v$,
the unit skew flow of the oriented edge $(a, b)$ at the ordered pair $(u, v)$ is the integer
$[u = a \text{ and } v = b] - [u = b \text{ and } v = a]$, where $[P]$ is $1$ if $P$ holds
and $0$ otherwise. -/
def localDelta {V : Type*} [DecidableEq V]
    (first second source target : V) : Int :=
  (if source = first ∧ target = second then 1 else 0) -
    if source = second ∧ target = first then 1 else 0

/-- **Edge delta of a path.** For a list $P$ of elements of a set $V$ and elements $u, v$
of $V$, the edge delta of $P$ at $(u, v)$ is the integer obtained as the number of
consecutive pairs of $P$ equal to $(u, v)$ minus the number of consecutive pairs of $P$
equal to $(v, u)$, counted with multiplicity. It is $0$ when $P$ has fewer than two
elements. -/
def edgeDelta {V : Type*} [DecidableEq V] : List V → V → V → Int
  | [] | [_] => fun _ _ => 0
  | first :: second :: rest => fun source target =>
      localDelta first second source target +
        edgeDelta (second :: rest) source target

/-- **Augmenting a flow along a path.** Given an integer flow matrix $f$ on the vertices
$\{0, \dots, n-1\}$, a list of vertices $P$ and an integer $a$, the augmentation of $f$
along $P$ by $a$ is the matrix whose entry at $(u, v)$ is $f(u, v) + a \cdot d$, where $d$
is the number of consecutive pairs of $P$ equal to $(u, v)$ minus the number of
consecutive pairs of $P$ equal to $(v, u)$, counted with multiplicity. -/
def augment {n : Nat} (flow : Flow n) (path : List (Fin n))
    (amount : Int) : Flow n :=
  fun source target => flow source target + amount * edgeDelta path source target

theorem edgeDelta_swap {V : Type*} [DecidableEq V]
    (path : List V) (u v : V) :
    edgeDelta path v u = -edgeDelta path u v := by
  induction path with
  | nil => simp [edgeDelta]
  | cons first rest induction =>
      cases rest with
      | nil => simp [edgeDelta]
      | cons second tail =>
          simp only [edgeDelta, induction]
          unfold localDelta
          grind

private theorem fst_mem_of_mem_pathEdges {V : Type*} {path : List V}
    {u v : V} (member : (u, v) ∈ pathEdges path) : u ∈ path := by
  induction path with
  | nil => simp [pathEdges] at member
  | cons first rest induction =>
      cases rest <;> grind [pathEdges]

/-- For a list of distinct vertices with decidable equality, the edge delta at an ordered pair is
at most one if the pair occurs as a step of the list, and at most zero otherwise. -/
private theorem edgeDelta_le {V : Type*} [DecidableEq V] {path : List V} (nodup : path.Nodup)
    (u v : V) : edgeDelta path u v ≤ if (u, v) ∈ pathEdges path then 1 else 0 := by
  induction path with
  | nil => simp [edgeDelta, pathEdges]
  | cons first rest induction =>
      have tailBound := induction nodup.of_cons
      cases rest with
      | nil => simp [edgeDelta, pathEdges]
      | cons second tail =>
          have absent : (first, second) ∉ pathEdges (second :: tail) :=
            fun h => (List.nodup_cons.mp nodup).1 (fst_mem_of_mem_pathEdges h)
          simp only [edgeDelta, localDelta, pathEdges_cons, List.mem_cons, Prod.mk.injEq]
          grind

private theorem edge_of_mem_pathEdges {V : Type*} {graph : DirectedAdjacency V}
    {source sink u v : V} {path : List V}
    (chain : path.IsChainFromTo graph.Edge source sink)
    (member : (u, v) ∈ pathEdges path) : graph.Edge u v := by
  induction chain using List.IsChainFromTo.head_induction_on with
  | h_refl => simp [pathEdges] at member
  | @h_head first second last rest edge chain induction =>
      cases rest with
      | nil => exact False.elim (chain.ne_nil rfl)
      | cons head tail =>
          have headEq : head = second := chain.head_eq
          subst head
          simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at member
          rcases member with ⟨rfl, rfl⟩ | member
          · exact edge
          · exact induction member

private theorem edgeDelta_sum {n : Nat} {path : List (Fin n)}
    {source sink : Fin n} (chain : path.IsChainFromTo
      (fun _ _ => True) source sink) (vertex : Fin n) :
    (∑ target, edgeDelta path vertex target) =
      (if vertex = source then 1 else 0) - if vertex = sink then 1 else 0 := by
  induction chain using List.IsChainFromTo.head_induction_on with
  | h_refl => simp [edgeDelta]
  | @h_head first second last rest _ chain induction =>
      obtain ⟨tail, rfl⟩ : ∃ tail, rest = second :: tail :=
        ⟨rest.tail, by rw [← chain.head_eq, List.cons_head_tail]⟩
      simp only [edgeDelta, localDelta, Finset.sum_add_distrib, Finset.sum_sub_distrib, induction]
      simp [ite_and]

private theorem chain_true_of_chain {V : Type*} {relation : V → V → Prop}
    {path : List V} {source sink : V}
    (chain : path.IsChainFromTo relation source sink) :
    path.IsChainFromTo (fun _ _ => True) source sink := by
  exact ⟨chain.isChain.imp fun _ _ _ => trivial, chain.ne_nil,
    chain.head_eq, chain.getLast_eq⟩

/-- Fix a natural-number capacity matrix and an integer flow matrix on $n$ vertices. For any list
of vertices, the bottleneck is a lower bound for the residual capacities of consecutive pairs.
It is attained at some pair unless there are no pairs, in which case it is zero. -/
private theorem pathBottleneck_spec {n : Nat} (capacity : Fin n → Fin n → Nat) (flow : Flow n)
    (path : List (Fin n)) :
    (∀ u v, (u, v) ∈ pathEdges path →
      pathBottleneck capacity flow path ≤ residualAmount capacity flow u v) ∧
    (pathEdges path = [] ∧ pathBottleneck capacity flow path = 0 ∨
      ∃ u v, (u, v) ∈ pathEdges path ∧
        pathBottleneck capacity flow path = residualAmount capacity flow u v) := by
  induction path with
  | nil => simp [pathBottleneck, pathEdges]
  | cons first tail induction =>
      rcases tail with _ | ⟨second, _ | ⟨third, rest⟩⟩
      · simp [pathBottleneck, pathEdges]
      · simp [pathBottleneck, pathEdges]
      · rw [pathEdges_cons, pathBottleneck]
        grind [pathEdges]

/-- **Augmenting paths have positive bottleneck.** Let $c$ be a capacity matrix with
natural-number entries and $f$ any integer matrix (the flow) on the vertices $0, \dots, n - 1$,
and let $s \ne t$ be vertices. If $p$ is a duplicate-free path from $s$ to $t$ in the residual
graph of $c$ and $f$, then the bottleneck of $p$, the minimum of $c(u, v) - f(u, v)$ over
consecutive vertices $u, v$ of $p$, is positive. -/
theorem pathBottleneck_pos {n : Nat}
    (capacity : Fin n → Fin n → Nat) (flow : Flow n)
    {source sink : Fin n} (source_ne_sink : source ≠ sink)
    {path : List (Fin n)}
    (pathSpec : IsPath (residualGraph capacity flow) source sink path) :
    0 < pathBottleneck capacity flow path := by
  obtain ⟨noEdges, -⟩ | ⟨u, v, member, equality⟩ := (pathBottleneck_spec capacity flow path).2
  · obtain ⟨chain, -⟩ := pathSpec
    obtain _ | ⟨a, _ | ⟨b, rest⟩⟩ := path
    · exact (chain.ne_nil rfl).elim
    · exact (source_ne_sink (chain.head_eq.symm.trans chain.getLast_eq)).elim
    · simp [pathEdges] at noEdges
  · rw [equality]
    exact sub_pos.mpr ((residualGraph_edge_iff ..).mp (edge_of_mem_pathEdges pathSpec.1 member))

private theorem flowValue_augment_eq {n : Nat} {source sink vertex : Fin n} {flow : Flow n}
    {path : List (Fin n)} {amount : Int}
    (chain : path.IsChainFromTo (fun _ _ => True) source sink) :
    flowValue vertex (augment flow path amount) = flowValue vertex flow +
      amount * ((if vertex = source then 1 else 0) - if vertex = sink then 1 else 0) := by
  rw [← edgeDelta_sum chain vertex]
  exact Finset.sum_add_distrib.trans (congrArg (flowValue vertex flow + ·)
    (map_sum (AddMonoidHom.mulLeft amount) _ _).symm)

/-- **Augmentation within residual capacities preserves feasibility.** Let $c$ be a
capacity matrix with natural-number entries on the vertices $\{0, \dots, n-1\}$, let $s$
and $t$ be vertices, and let $f$ be a flow that is feasible for $c$, $s$, $t$. Let
$P = (v_0, \dots, v_k)$ be a nonempty list of pairwise distinct vertices with $v_0 = s$ and
$v_k = t$, and let $a$ be an integer with $0 \le a$ and
$a \le c(v_i, v_{i+1}) - f(v_i, v_{i+1})$ for every $i < k$. Then the augmentation of $f$
along $P$ by $a$ is feasible for $c$, $s$, $t$. -/
theorem augment_feasible {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (flow : Flow n) (feasible : IsFeasible capacity source sink flow)
    (path : List (Fin n)) (pathSpec : path.Nodup) (amount : Int)
    (amount_nonneg : 0 ≤ amount)
    (amount_le_residual : ∀ u v, (u, v) ∈ pathEdges path →
      amount ≤ residualAmount capacity flow u v)
    (chain : path.IsChainFromTo (fun _ _ => True) source sink) :
    IsFeasible capacity source sink (augment flow path amount) := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun vertex vertex_ne_source vertex_ne_sink => ?_⟩
  · simp only [augment]
    rw [feasible.1 u v, edgeDelta_swap path v u, mul_neg, neg_add]
  · have delta := Int.mul_le_mul_of_nonneg_left (edgeDelta_le pathSpec u v) amount_nonneg
    simp only [augment]
    split at delta
    · rename_i member
      have bound : amount ≤ (capacity u v : Int) - flow u v := amount_le_residual u v member
      rw [mul_one] at delta
      omega
    · rw [mul_zero] at delta
      exact (add_le_of_nonpos_right delta).trans (feasible.2.1 u v)
  · have := feasible.2.2 vertex vertex_ne_source vertex_ne_sink
    simp [flowValue_augment_eq chain, vertex_ne_source, vertex_ne_sink, this]

/-- **Augmenting along a path changes the flow value by the amount.** Let $s \ne t$ be vertices,
$f$ a flow, $a$ an integer, and $p$ a nonempty list of vertices whose first entry is $s$ and whose
last entry is $t$. Then the net flow leaving $s$ under the flow obtained by augmenting $f$ along
$p$ by $a$ equals the net flow leaving $s$ under $f$, plus $a$.

No feasibility of $f$, no edge condition on consecutive entries of $p$, and no duplicate-freeness
of $p$ is needed. -/
theorem flowValue_augment {n : Nat} (source sink : Fin n)
    (source_ne_sink : source ≠ sink) (flow : Flow n)
    (path : List (Fin n)) (amount : Int)
    (chain : path.IsChainFromTo (fun _ _ => True) source sink) :
    flowValue source (augment flow path amount) = flowValue source flow + amount := by
  simp [flowValue_augment_eq chain, source_ne_sink]

/-- **Bottleneck augmentation preserves feasibility.** Let $c$ be a capacity matrix with
natural-number entries on the vertices $\{0, \dots, n-1\}$, let $s$ and $t$ be vertices,
and let $f$ be a flow that is feasible for $c$, $s$, $t$. If $P$ is a path from $s$ to $t$
in the residual graph of $f$, that is, a nonempty list of pairwise distinct vertices
starting at $s$ and ending at $t$ whose consecutive pairs are residual edges, then the
augmentation of $f$ along $P$ by the bottleneck of $P$ is again feasible for $c$, $s$,
$t$. -/
theorem augment_pathBottleneck_feasible {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (flow : Flow n) (feasible : IsFeasible capacity source sink flow)
    (path : List (Fin n))
    (pathSpec : IsPath (residualGraph capacity flow) source sink path) :
    IsFeasible capacity source sink
      (augment flow path (pathBottleneck capacity flow path)) := by
  have spec := pathBottleneck_spec capacity flow path
  refine augment_feasible capacity source sink flow feasible path pathSpec.2 _ ?_ spec.1
    (chain_true_of_chain pathSpec.1)
  obtain ⟨-, zero⟩ | ⟨u, v, member, equality⟩ := spec.2
  · exact zero.ge
  · rw [equality]
    exact (sub_pos.mpr
      ((residualGraph_edge_iff ..).mp (edge_of_mem_pathEdges pathSpec.1 member))).le

/-- **One augmenting-path step.** Let $c$ be a capacity matrix with natural-number entries on the
vertices $\{0, \dots, n - 1\}$, let $s$ be a source and $t$ a sink, and let $f$ be a flow (an
integer-valued matrix on pairs of vertices). Run the breadth-first shortest-path search from $s$ to
$t$ in the residual graph of $f$ with respect to $c$. If it finds no path, the step returns $f$. If
it returns a path $P$, let $b$ be the bottleneck of $P$, the least residual capacity
$c(u, v) - f(u, v)$ over the edges $(u, v)$ of $P$ (and $b = 0$ if $P$ has no edges); the step
returns $f$ augmented along $P$ by $b$, that is, $b$ is added to $f(u, v)$ and subtracted from
$f(v, u)$ for each edge $(u, v)$ of $P$. -/
def step {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) (flow : Flow n) : Flow n :=
  match shortestPath (residualGraph capacity flow) source sink with
  | none => flow
  | some path => augment flow path (pathBottleneck capacity flow path)

/-- Let $c$ be a capacity function and $s \ne t$ vertices. If the breadth-first search finds a
shortest path $P$ from $s$ to $t$ in the residual graph of a flow $f$, then augmenting $f$ along
$P$ by the bottleneck of $P$ strictly raises the net flow leaving $s$. -/
private theorem flowValue_lt_augment_of_shortestPath {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n) (source_ne_sink : source ≠ sink)
    {flow : Flow n} {path : List (Fin n)}
    (pathResult : shortestPath (residualGraph capacity flow) source sink = some path) :
    flowValue source flow <
      flowValue source (augment flow path (pathBottleneck capacity flow path)) := by
  have pathSpec := (shortestPath_sound pathResult).1
  rw [flowValue_augment source sink source_ne_sink flow path
    (pathBottleneck capacity flow path) (chain_true_of_chain pathSpec.1)]
  have positive := pathBottleneck_pos capacity flow source_ne_sink pathSpec
  omega

/-- **One augmentation step keeps or strictly raises the flow value.** Let $c$ be a capacity
function and $s \ne t$ vertices. For every flow $f$, the flow obtained from $f$ by one step of
bottleneck augmentation either has the same net flow leaving $s$ as $f$, or a strictly larger
one. -/
theorem flowValue_step {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) (source_ne_sink : source ≠ sink) (flow : Flow n) :
    flowValue source (step capacity source sink flow) = flowValue source flow ∨
      flowValue source flow < flowValue source (step capacity source sink flow) := by
  unfold step
  split
  · exact Or.inl rfl
  · rename_i path pathResult
    exact Or.inr
      (flowValue_lt_augment_of_shortestPath capacity source sink source_ne_sink pathResult)

/-- **Augmenting-path iteration with fuel.** Let $c$ be a capacity matrix with natural-number
entries on the vertices $\{0, \dots, n - 1\}$, let $s$ be a source and $t$ a sink, let $k$ be a fuel
bound and let $f$ be a flow (an integer-valued matrix on pairs of vertices). The iteration returns
$f$ if $k = 0$ or $s = t$. Otherwise it runs the breadth-first shortest-path search from $s$ to $t$
in the residual graph of $f$ with respect to $c$. If the search finds no path, the iteration returns
$f$. If it returns a path $P$, let $b$ be the bottleneck of $P$, the least residual capacity
$c(u, v) - f(u, v)$ over the edges $(u, v)$ of $P$; the iteration augments $f$ along $P$ by $b$,
adding $b$ to $f(u, v)$ and subtracting $b$ from $f(v, u)$ for each edge $(u, v)$ of $P$, and
continues from the augmented flow with fuel $k - 1$. -/
def run {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) : Nat → Flow n → Flow n
  | 0, flow => flow
  | fuel + 1, flow =>
      if source = sink then flow
      else
        match shortestPath (residualGraph capacity flow) source sink with
        | none => flow
        | some path => run capacity source sink fuel
            (augment flow path (pathBottleneck capacity flow path))

/-- Fix a natural-number capacity matrix on $n$ vertices and distinct vertices $s$ and $t$.
Starting with any integer flow matrix and fuel $k \in \mathbb{N}$, the loop never lowers the net
flow out of $s$. If the search from $s$ to $t$ succeeds in the final residual graph, the net flow
out of $s$ has increased by at least $k$. -/
private theorem run_progress {n : Nat} (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (source_ne_sink : source ≠ sink) (fuel : Nat) (flow : Flow n) :
    flowValue source flow ≤ flowValue source (run capacity source sink fuel flow) ∧
      (shortestPath (residualGraph capacity (run capacity source sink fuel flow))
        source sink ≠ none →
        flowValue source flow + fuel ≤ flowValue source (run capacity source sink fuel flow)) := by
  induction fuel generalizing flow with
  | zero => simp [run]
  | succ fuel induction =>
      simp only [run, source_ne_sink, ↓reduceIte]
      cases result : shortestPath (residualGraph capacity flow) source sink with
      | none => simp [result]
      | some path =>
          have progress :=
            flowValue_lt_augment_of_shortestPath capacity source sink source_ne_sink result
          obtain ⟨later, final⟩ :=
            induction (augment flow path (pathBottleneck capacity flow path))
          exact ⟨progress.le.trans later, fun h => le_trans (by omega) (final h)⟩

/-- **The augmentation loop never decreases the flow value.** Let $c$ be a capacity function and
$s \ne t$ vertices. For every flow $f$ and every natural number $k$, the net flow leaving $s$
after running at most $k$ rounds of bottleneck augmentation from $f$ is at least the net flow
leaving $s$ under $f$. -/
theorem flowValue_le_run {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) (source_ne_sink : source ≠ sink)
    (fuel : Nat) (flow : Flow n) :
    flowValue source flow ≤ flowValue source (run capacity source sink fuel flow) :=
  (run_progress capacity source sink source_ne_sink fuel flow).1

/-- **Source capacity.** For a capacity matrix $c$ with natural-number entries on the vertices
$\{0, \dots, n - 1\}$ and a source $s$, the source capacity is the total capacity leaving $s$,
namely $\sum_{v} c(s, v)$, where $v$ ranges over all vertices, including $s$ itself. -/
def sourceCapacity {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source : Fin n) : Nat :=
  ∑ target, capacity source target

/-- **Edmonds–Karp maximum flow.** Let $c$ be a capacity function assigning a natural number
$c(u, v)$ to each ordered pair of vertices, and let $s$ and $t$ be vertices. If $s = t$, the
Edmonds–Karp flow is the zero flow. Otherwise it is the result of running at most $C + 1$ rounds
of bottleneck augmentation from the zero flow, where $C = \sum_v c(s, v)$ is the total capacity
leaving $s$: each round looks for a shortest path from $s$ to $t$ in the residual graph, stops if
there is none, and otherwise augments the flow along that path by its bottleneck. -/
def edmondsKarp {n : Nat} (capacity : Fin n → Fin n → Nat)
    (source sink : Fin n) : Flow n :=
  if source = sink then zeroFlow n
  else run capacity source sink (sourceCapacity capacity source + 1) (zeroFlow n)

private theorem run_feasible {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (fuel : Nat) (flow : Flow n) (feasible : IsFeasible capacity source sink flow) :
    IsFeasible capacity source sink (run capacity source sink fuel flow) := by
  induction fuel generalizing flow with
  | zero => exact feasible
  | succ fuel induction =>
      by_cases source_eq_sink : source = sink
      · simpa [run, source_eq_sink] using feasible
      · simp only [run, source_eq_sink, ↓reduceIte]
        cases result : shortestPath (residualGraph capacity flow) source sink with
        | none => exact feasible
        | some path =>
            exact induction (augment flow path (pathBottleneck capacity flow path))
              (augment_pathBottleneck_feasible capacity source sink flow feasible path
                (shortestPath_sound result).1)

/-- **The Edmonds–Karp flow is feasible.** For every capacity matrix $c$ with
natural-number entries on the vertices $\{0, \dots, n-1\}$ and all vertices $s$ and $t$,
the flow $f$ returned by the Edmonds–Karp algorithm on $c$, $s$, $t$ is feasible for $c$,
$s$, $t$: it is skew-symmetric, satisfies $f(u, v) \le c(u, v)$ for all vertices $u, v$,
and has zero net outflow at every vertex other than $s$ and $t$. -/
theorem edmondsKarp_feasible {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n) :
    IsFeasible capacity source sink (edmondsKarp capacity source sink) := by
  unfold edmondsKarp
  split
  · exact zeroFlow_feasible capacity source sink
  · exact run_feasible capacity source sink _ _
      (zeroFlow_feasible capacity source sink)

/-- **The iteration stops when there is no augmenting path.** Let $c$ be a capacity matrix with
natural-number entries on the vertices $\{0, \dots, n - 1\}$, let $s$ and $t$ be vertices, and let
$f$ be a flow (an integer-valued matrix on pairs of vertices). If the breadth-first shortest-path
search finds no path from $s$ to $t$ in the residual graph of $f$ with respect to $c$, then for
every fuel bound $k$, the augmenting-path iteration started at $f$ with fuel $k$ returns $f$. -/
theorem run_eq_of_no_path {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (flow : Flow n)
    (noPath : shortestPath (residualGraph capacity flow) source sink = none) :
    ∀ fuel, run capacity source sink fuel flow = flow := by
  intro fuel
  cases fuel <;> simp [run, noPath]

/-- **The flow value is at most the source capacity.** Let $c$ be a capacity function, $s$ and
$t$ vertices, and $f$ a flow that is feasible for $c$, $s$ and $t$. Then the net flow leaving $s$
under $f$ is at most $\sum_v c(s, v)$, the total capacity leaving $s$. -/
theorem flowValue_le_sourceCapacity {n : Nat}
    {capacity : Fin n → Fin n → Nat} {source sink : Fin n}
    {flow : Flow n} (feasible : IsFeasible capacity source sink flow) :
    flowValue source flow ≤ (sourceCapacity capacity source : Int) :=
  (Finset.sum_le_sum fun target _ => feasible.2.1 source target).trans_eq
    (map_sum (Nat.castAddMonoidHom Int) _ _).symm

/-- **No augmenting path remains after Edmonds–Karp.** Let $c$ be a capacity matrix with
natural-number entries on the vertices $\{0, \dots, n-1\}$ and let $s$ and $t$ be distinct
vertices. Then $t$ is not reachable from $s$ in the residual graph of the flow returned
by the Edmonds–Karp algorithm on $c$, $s$, $t$. -/
theorem edmondsKarp_no_augmenting_path {n : Nat}
    (capacity : Fin n → Fin n → Nat) {source sink : Fin n}
    (source_ne_sink : source ≠ sink) :
    ¬ (residualGraph capacity (edmondsKarp capacity source sink)).Reachable source sink := by
  simp only [edmondsKarp, source_ne_sink, ↓reduceIte]
  rw [← shortestPath_eq_none_iff_not_reachable]
  by_contra pathRemains
  have valueBound := (run_progress capacity source sink source_ne_sink _ _).2 pathRemains
  have bound := flowValue_le_sourceCapacity (run_feasible capacity source sink
    (sourceCapacity capacity source + 1) _ (zeroFlow_feasible capacity source sink))
  have zeroValue : flowValue source (zeroFlow n) = 0 := by simp [flowValue, zeroFlow]
  omega

/-- **Cut capacity.** For a capacity matrix $c$ with natural-number entries on the vertices
$\{0, \dots, n-1\}$ and a set $S$ of vertices, the capacity of the cut $S$ is the integer
$\sum_{u \in S} \sum_{v \notin S} c(u, v)$. -/
def cutCapacity {n : Nat} (capacity : Fin n → Fin n → Nat)
    (cut : Finset (Fin n)) : Int :=
  ∑ u ∈ cut, ∑ v ∈ (Finset.univ : Finset (Fin n)) \ cut, (capacity u v : Int)

private theorem cutFlow_eq {n : Nat} {source sink : Fin n}
    {flow : Flow n} (skew : ∀ u v, flow u v = -flow v u)
    (conservation : ∀ v, v ≠ source → v ≠ sink → flowValue v flow = 0)
    (cut : Finset (Fin n)) (sourceMem : source ∈ cut) (sinkNotMem : sink ∉ cut) :
    flowValue source flow =
      ∑ u ∈ cut, ∑ v ∈ (Finset.univ : Finset (Fin n)) \ cut, flow u v := by
  have internalZero : ∑ u ∈ cut, ∑ v ∈ cut, flow u v = 0 := by
    have negSelf : ∑ u ∈ cut, ∑ v ∈ cut, flow u v = ∑ u ∈ cut, ∑ v ∈ cut, -flow v u :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => skew u v
    simp only [Finset.sum_neg_distrib] at negSelf
    rw [Finset.sum_comm (f := fun u v => flow v u)] at negSelf
    omega
  rw [← Finset.sum_eq_single_of_mem (f := fun u => flowValue u flow) source sourceMem
    fun v hv hne => conservation v hne fun equal => sinkNotMem (equal ▸ hv)]
  simp_rw [flowValue, ← Finset.sum_sdiff (Finset.subset_univ cut), Finset.sum_add_distrib]
  rw [internalZero, add_zero]

/-- **Weak max-flow min-cut duality.** Let $c$ be a capacity function, $s$ and $t$ vertices, and
$f$ a flow that is feasible for $c$, $s$ and $t$. For every set $S$ of vertices with $s \in S$
and $t \notin S$, the net flow leaving $s$ under $f$ is at most the capacity of the cut $S$,
namely $\sum_{u \in S} \sum_{v \notin S} c(u, v)$. -/
theorem flowValue_le_cutCapacity {n : Nat}
    (capacity : Fin n → Fin n → Nat) (source sink : Fin n)
    (flow : Flow n) (feasible : IsFeasible capacity source sink flow)
    (cut : Finset (Fin n)) (sourceMem : source ∈ cut) (sinkNotMem : sink ∉ cut) :
    flowValue source flow ≤ cutCapacity capacity cut := by
  rw [cutFlow_eq feasible.1 feasible.2.2 cut sourceMem sinkNotMem]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => feasible.2.1 u v

/-- **Residual cut.** Let $c$ be a capacity matrix assigning a natural number $c(u, v)$ to each
ordered pair of vertices among $0, \dots, n - 1$, let $f$ be a flow on these vertices, and let $s$
be a vertex. The residual cut of $c$, $f$ and $s$ is the set of vertices visited by breadth-first
search from $s$ in the residual graph of $c$ and $f$, that is, the set of vertices reachable from
$s$ in that residual graph. -/
def residualCut {n : Nat} (capacity : Fin n → Fin n → Nat)
    (flow : Flow n) (source : Fin n) : Finset (Fin n) :=
  (bfs (residualGraph capacity flow) source).order.toFinset

private theorem mem_residualCut {n : Nat} {capacity : Fin n → Fin n → Nat} {flow : Flow n}
    {source vertex : Fin n} : vertex ∈ residualCut capacity flow source ↔
      (residualGraph capacity flow).Reachable source vertex := by
  rw [residualCut, List.mem_toFinset, order_mem_iff_reachable]

private theorem residualCut_saturated {n : Nat}
    (capacity : Fin n → Fin n → Nat) (flow : Flow n) (source : Fin n)
    (feasible : ∀ u v, flow u v ≤ (capacity u v : Int))
    {u v : Fin n} (uMem : u ∈ residualCut capacity flow source)
    (vNotMem : v ∉ residualCut capacity flow source) :
    flow u v = (capacity u v : Int) := by
  rw [mem_residualCut] at uMem vNotMem
  exact le_antisymm (feasible u v) (not_lt.mp fun residual =>
    vNotMem (uMem.tail ((residualGraph_edge_iff capacity flow u v).mpr residual)))

/-- **The Edmonds–Karp flow value equals its residual cut capacity.** Let $c$ be a capacity
matrix with natural-number entries on the vertices $\{0, \dots, n-1\}$, let $s$ and $t$ be
distinct vertices, and let $f$ be the flow returned by the Edmonds–Karp algorithm on $c$,
$s$, $t$. Then the net flow of $f$ out of $s$ equals the capacity of the cut formed by the
vertices reachable from $s$ in the residual graph of $f$. -/
theorem edmondsKarp_minCut {n : Nat}
    (capacity : Fin n → Fin n → Nat) {source sink : Fin n}
    (source_ne_sink : source ≠ sink) :
    flowValue source (edmondsKarp capacity source sink) =
      cutCapacity capacity
        (residualCut capacity (edmondsKarp capacity source sink) source) := by
  have feasible := edmondsKarp_feasible capacity source sink
  rw [cutFlow_eq feasible.1 feasible.2.2 _ (mem_residualCut.mpr .refl)
    (mem_residualCut.not.mpr (edmondsKarp_no_augmenting_path capacity source_ne_sink))]
  exact Finset.sum_congr rfl fun u uMem => Finset.sum_congr rfl fun v vMem =>
    residualCut_saturated capacity _ source feasible.2.1 uMem (Finset.mem_sdiff.mp vMem).2

/-- **Maximality of the Edmonds–Karp flow.** Let $c$ be a capacity matrix with
natural-number entries on the vertices $\{0, \dots, n-1\}$, let $s$ and $t$ be distinct
vertices, and let $f$ be the flow returned by the Edmonds–Karp algorithm on $c$, $s$, $t$.
Then every integer flow $g$ that is feasible for $c$, $s$, $t$ has value at $s$ at most
the value of $f$ at $s$, where the value of a flow at $s$ is its net flow out of $s$. -/
theorem edmondsKarp_maximal {n : Nat}
    (capacity : Fin n → Fin n → Nat) {source sink : Fin n}
    (source_ne_sink : source ≠ sink) (candidate : Flow n)
    (candidate_feasible : IsFeasible capacity source sink candidate) :
    flowValue source candidate ≤ flowValue source (edmondsKarp capacity source sink) := by
  rw [edmondsKarp_minCut capacity source_ne_sink]
  exact flowValue_le_cutCapacity capacity source sink candidate candidate_feasible _
    (mem_residualCut.mpr .refl)
    (mem_residualCut.not.mpr (edmondsKarp_no_augmenting_path capacity source_ne_sink))

end Cslib.Algorithms.Lean.EdmondsKarp
