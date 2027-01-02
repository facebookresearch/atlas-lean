/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Basic
public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Integer shortest paths in topological order

This is the integer-weight milestone of CLRS, fourth edition, Section 22.2,
pages 616-619. It reuses the weighted edge occurrences, paths, and distance
output of Bellman-Ford, but relaxes outgoing edges in one topological pass.
Negative weights and different-weight parallel edges are supported.

The public core requires a complete certified topological order. The total
wrapper uses the existing Kahn sorter and returns its processed/remainder
failure data when the graph contains any cycle, including an unreachable one.

The cost records actual vertex visits, edge-relaxation attempts, and successful
distance installations. Topology, initialization, stable bucketization, vector
access/update, arithmetic and predecessor extraction are uncharged. This is
not the source's full linear running-time theorem. Generic real weights,
deterministic full cost, and longest paths remain separate milestones.

Retained Lean was authored by Codex at Adam Kiezun's explicit selection.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DAGShortestPaths

open BellmanFord

/-- **Cost of the DAG shortest-path pass.** The cost of the one-pass relaxation in topological
order consists of three natural-number counters: the number of vertices taken from the order, the
number of edge occurrences checked for relaxation, and the number of distance installations
(strict improvements or first finite distances).

Preparation and topological sorting are not counted. -/
public structure Cost where
  /-- Vertices taken from the certified order. -/
  vertexVisits : Nat
  /-- Original weighted edge occurrences checked for relaxation. -/
  edgeRelaxations : Nat
  /-- Strict improvements or first finite distances installed. -/
  distanceUpdates : Nat
  deriving DecidableEq, Repr

public instance : Zero Cost := ⟨⟨0, 0, 0⟩⟩

public instance : Add Cost :=
  ⟨fun left right =>
    ⟨left.vertexVisits + right.vertexVisits,
      left.edgeRelaxations + right.edgeRelaxations,
      left.distanceUpdates + right.distanceUpdates⟩⟩

@[simp] private theorem vertexVisits_zero : (0 : Cost).vertexVisits = 0 := rfl
@[simp] private theorem edgeRelaxations_zero : (0 : Cost).edgeRelaxations = 0 := rfl
@[simp] private theorem distanceUpdates_zero : (0 : Cost).distanceUpdates = 0 := rfl
@[simp] private theorem vertexVisits_add (left right : Cost) :
    (left + right).vertexVisits = left.vertexVisits + right.vertexVisits := rfl
@[simp] private theorem edgeRelaxations_add (left right : Cost) :
    (left + right).edgeRelaxations = left.edgeRelaxations + right.edgeRelaxations := rfl
@[simp] private theorem distanceUpdates_add (left right : Cost) :
    (left + right).distanceUpdates = left.distanceUpdates + right.distanceUpdates := rfl

@[no_expose] private def install {n : Nat} (state : Distances n) (edge : Edge n)
    (value : Int) : TimeM Cost (Distances n) := do
  TimeM.tick ⟨0, 0, 1⟩
  pure { state with
    distance := state.distance.set edge.target.val (some value)
    predecessor := state.predecessor.set edge.target.val (some edge) }

@[no_expose] private def relaxEdge {n : Nat} (state : Distances n) (edge : Edge n) :
    TimeM Cost (Distances n) := do
  TimeM.tick ⟨0, 1, 0⟩
  match state.distance.get edge.source with
  | none => pure state
  | some sourceDistance =>
      let value := sourceDistance + edge.weight
      match state.distance.get edge.target with
      | none => install state edge value
      | some previous =>
          if value < previous then install state edge value else pure state

@[no_expose] private def relaxOutgoing {n : Nat} :
    List (Edge n) → Distances n → TimeM Cost (Distances n)
  | [], state => pure state
  | edge :: rest, state => do
      let state ← relaxEdge state edge
      relaxOutgoing rest state

/-- Bucket the original edge occurrences by source in one cons fold followed
by one reverse per bucket, preserving source occurrence order and multiplicity. -/
@[no_expose] private def bucketize {n : Nat} (edges : List (Edge n)) :
    Vector (List (Edge n)) n :=
  (edges.foldl (fun acc edge => acc.set edge.source (edge :: acc.get edge.source))
    (Vector.replicate n [])).map List.reverse

private theorem get_set {α : Type*} {n : Nat} (values : Vector α n) (updated index : Fin n)
    (value : α) : (values.set updated value).get index =
      if index = updated then value else values.get index := by
  simp only [Fin.ext_iff, eq_comm (a := index.val)]
  exact Vector.getElem_set updated.isLt index.isLt

/-- The outgoing bucket preserves the original filtered occurrence list exactly. -/
private theorem bucketize_eq {n : Nat} (edges : List (Edge n)) (vertex : Fin n) :
    (bucketize edges).get vertex = edges.filter (fun edge => edge.source = vertex) := by
  have key (acc : Vector (List (Edge n)) n) :
      (edges.foldl (fun acc edge => acc.set edge.source (edge :: acc.get edge.source))
        acc).get vertex =
        (edges.filter (fun edge => edge.source = vertex)).reverse ++ acc.get vertex := by
    induction edges generalizing acc with
    | nil => simp
    | cons edge rest ih =>
        rw [List.foldl_cons, ih, get_set]
        by_cases h : vertex = edge.source <;> simp [h, Ne.symm]
  have hmap (v : Vector (List (Edge n)) n) :
      (v.map List.reverse).get vertex = (v.get vertex).reverse := by simp [Vector.get]
  rw [bucketize, hmap, key]
  simp [Vector.get]

/-- Adapt completed stable buckets to the canonical directed adjacency API. -/
@[no_expose] private def bucketGraph {n : Nat}
    (buckets : Vector (List (Edge n)) n) : DirectedAdjacency (Fin n) where
  vertices := List.finRange n
  vertices_nodup := List.nodup_finRange n
  vertices_complete := List.mem_finRange
  adjacency vertex := (buckets.get vertex).map Edge.target

/-- Stable buckets retain the canonical adjacency list's order and multiplicity. -/
private theorem bucketGraph_eq {n : Nat} (edges : List (Edge n)) :
    bucketGraph (bucketize edges) = toDirectedAdjacency edges := by
  unfold bucketGraph toDirectedAdjacency
  congr 1
  funext vertex
  rw [bucketize_eq]

@[no_expose] private def pass {n : Nat} (buckets : Fin n → List (Edge n)) :
    List (Fin n) → Distances n → TimeM Cost (Distances n)
  | [], state => pure state
  | vertex :: rest, state => do
      TimeM.tick ⟨1, 0, 0⟩
      let state ← relaxOutgoing (buckets vertex) state
      pass buckets rest state

@[no_expose] private def initialState {n : Nat} (source : Fin n) : Distances n where
  source := source
  distance := Vector.ofFn fun vertex => if vertex = source then some 0 else none
  predecessor := Vector.replicate n none

/-- **One-pass DAG shortest-path relaxation.** Let $E$ be a list of integer-weighted directed
edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a source vertex, and let
$\sigma$ be a topological order of the directed graph obtained from $E$ by forgetting weights.
The relaxation starts from distance estimate $0$ at $s$, infinite estimates at every other
vertex and no predecessor edges. It then takes the vertices $u$ of $\sigma$ in turn and relaxes
each occurrence $e$ in $E$ from $u$ to some $v$ with weight $c$, in the order of $E$: if the
estimate $d$ at $u$ is finite and the estimate at $v$ is infinite or greater than $d + c$, it
sets the estimate at $v$ to $d + c$ and the predecessor of $v$ to $e$. The result records $s$ as
its source together with the final estimates and predecessors. Its cost counts one vertex visit
per vertex of $\sigma$, one edge relaxation per occurrence relaxed, and one distance update per
estimate set.

The original edge occurrences are retained, so every parallel occurrence is checked. The proof
that $\sigma$ is a topological order is not used by the computation. -/
public def run {n : Nat} (edges : List (Edge n)) (source : Fin n) (order : List (Fin n))
    (_horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    TimeM Cost (Distances n) :=
  let buckets := bucketize edges
  pass (fun vertex => buckets.get vertex) order (initialState source)

/-- **Shortest paths in a DAG with a topology check.** Given a list $E$ of integer-weighted edges
on the vertices $0, \dots, n-1$ and a source $s$, run Kahn's topological sort on the directed graph
obtained from $E$ by forgetting weights. If it succeeds with order $\sigma$, start from distance
$0$ at $s$ and $\infty$ elsewhere, relax the outgoing edge occurrences of each vertex in the order
$\sigma$, and return the resulting distances and predecessor edges. If it fails after processing
the list $P$ of vertices and leaving the list $R$, return the error $(P, R)$. Only the relaxation
pass is charged in the recorded cost.

Failure preserves the sorter's processed and remaining lists; it does not return a cycle list. -/
public def dagShortestPaths {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    TimeM Cost (Except (List (Fin n) × List (Fin n)) (Distances n)) :=
  let buckets := bucketize edges
  match TopologicalSort.sort (bucketGraph buckets) with
  | .success order => do
      let result ← pass (fun vertex => buckets.get vertex) order (initialState source)
      pure (.ok result)
  | .failure processed remaining => pure (.error (processed, remaining))

private theorem relaxEdge_cost {n : Nat} (state : Distances n) (edge : Edge n) :
    (relaxEdge state edge).time.vertexVisits = 0 ∧
      (relaxEdge state edge).time.edgeRelaxations = 1 ∧
      (relaxEdge state edge).time.distanceUpdates ≤ 1 := by
  unfold relaxEdge
  split
  · simp
  split
  · simp [install]
  · dsimp only
    split <;> simp [install]

private theorem relaxOutgoing_cost {n : Nat} (outgoing : List (Edge n)) (state : Distances n) :
    (relaxOutgoing outgoing state).time.vertexVisits = 0 ∧
      (relaxOutgoing outgoing state).time.edgeRelaxations = outgoing.length ∧
      (relaxOutgoing outgoing state).time.distanceUpdates ≤ outgoing.length := by
  induction outgoing generalizing state with
  | nil => simp [relaxOutgoing]
  | cons edge rest ih =>
      have := relaxEdge_cost state edge
      have := ih (relaxEdge state edge).ret
      simp [relaxOutgoing]
      omega

private theorem pass_cost {n : Nat} (buckets : Fin n → List (Edge n)) (order : List (Fin n))
    (state : Distances n) :
    (pass buckets order state).time.vertexVisits = order.length ∧
      (pass buckets order state).time.edgeRelaxations =
        (order.map fun vertex => (buckets vertex).length).sum ∧
      (pass buckets order state).time.distanceUpdates ≤
        (pass buckets order state).time.edgeRelaxations := by
  induction order generalizing state with
  | nil => simp [pass]
  | cons vertex rest ih =>
      have := relaxOutgoing_cost (buckets vertex) state
      have := ih (relaxOutgoing (buckets vertex) state).ret
      simp [pass]
      omega

private theorem order_perm {n : Nat} {edges : List (Edge n)} {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    order.Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup horder.1 (List.nodup_finRange n)).mpr horder.2.1

/-- **The DAG shortest-path pass is charged one vertex visit per vertex.** Let $E$ be a list of
integer-weighted directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a
source vertex, and let $\sigma$ be a topological order of the directed graph obtained from $E$
by forgetting weights. The one-pass DAG shortest-path relaxation of $E$ from $s$ in the order
$\sigma$ is charged exactly $n$ vertex visits. -/
public theorem run_vertexVisits {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).time.vertexVisits = n := by
  simpa [run, (order_perm horder).length_eq] using (pass_cost _ order (initialState source)).1

/-- **Edge relaxation count of the DAG pass.** Let $E$ be a list of integer-weighted edges on $n$
vertices, $s$ a source, and $\sigma$ a topological order of the directed graph obtained from $E$ by
forgetting weights. In the cost of the one-pass relaxation from $s$ in the order $\sigma$, the
number of edge relaxations equals the length of $E$, with identical duplicate edges counted
separately. -/
public theorem run_edgeRelaxations {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).time.edgeRelaxations = edges.length := by
  refine (pass_cost _ order (initialState source)).2.1.trans ?_
  have huniv : order.toFinset = Finset.univ := by ext v; simp [(order_perm horder).mem_iff]
  simp only [bucketize_eq, ← List.countP_eq_length_filter]
  rw [← List.sum_toFinset _ horder.1, huniv]
  clear horder huniv
  induction edges with
  | nil => simp
  | cons edge rest ih => simp [List.countP_cons, Finset.sum_add_distrib, ih]

/-- **Distance updates are bounded by edge relaxations.** Let $E$ be a list of integer-weighted
edges on $n$ vertices, $s$ a source, and $\sigma$ a topological order of the directed graph
obtained from $E$ by forgetting weights. In the cost of the one-pass relaxation from $s$ in the
order $\sigma$, the number of distance installations is at most the number of edge relaxations.

Only actual strict improvements or first finite estimates install a predecessor. -/
public theorem run_distanceUpdates_le {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).time.distanceUpdates ≤
      (run edges source order horder).time.edgeRelaxations :=
  (pass_cost (fun vertex => (bucketize edges).get vertex) order (initialState source)).2.2

/-- The invariant of the pass over a topological order: facts about its distance record `state` once
the edge occurrences in `relaxed` have been relaxed. The record names `source` as its source, at
distance `0` and with no predecessor.
Each finite distance is the weight of a path in `edges` from `source` to that vertex, and each
vertex other than `source` at a finite distance has a predecessor. A predecessor edge is in
`relaxed`, ends at its vertex and starts at a finite distance; that distance plus its weight is the
distance of its vertex. If an edge in `relaxed` starts at a finite distance, the distance of its
target is finite and at most that distance plus its weight. -/
private structure Invariant {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (relaxed : List (Edge n)) (state : Distances n) : Prop where
  source_field : state.source = source
  source_zero : state.distance.get source = some 0
  source_pred_none : state.predecessor.get source = none
  realizes : ∀ vertex value, state.distance.get vertex = some value →
    ∃ path, IsWeightedPath edges source vertex path ∧ pathWeight path = value
  finite_pred : ∀ vertex value, state.distance.get vertex = some value → vertex ≠ source →
    ∃ edge, state.predecessor.get vertex = some edge
  predecessor : ∀ vertex edge, state.predecessor.get vertex = some edge →
    edge ∈ relaxed ∧ edge.target = vertex ∧ ∃ value,
      state.distance.get edge.source = some value ∧
      state.distance.get vertex = some (value + edge.weight)
  bounded : ∀ edge ∈ relaxed, ∀ value, state.distance.get edge.source = some value →
    ∃ value', state.distance.get edge.target = some value' ∧ value' ≤ value + edge.weight

private theorem initial_invariant {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    Invariant edges source [] (initialState source) := by
  have hd (vertex : Fin n) : (initialState source).distance.get vertex =
      if vertex = source then some 0 else none := by
    change (Vector.ofFn fun v => if v = source then some (0 : Int) else none)[vertex.val] = _
    simp
  have hp (vertex : Fin n) : (initialState source).predecessor.get vertex = none := by
    simp [initialState, Vector.get]
  refine ⟨rfl, by simp [hd], hp source, ?_, ?_, by simp [hp], by simp⟩
  · intro vertex value h
    obtain ⟨rfl, rfl⟩ : vertex = source ∧ 0 = value := by simpa [hd] using h
    exact ⟨[], by simp [IsWeightedPath], by simp [pathWeight]⟩
  · intro vertex value h
    simp_all

private theorem relaxEdge_cases {n : Nat} (state : Distances n) (edge : Edge n) :
    ((relaxEdge state edge).ret = state ∧
      ∀ value, state.distance.get edge.source = some value →
        ∃ value', state.distance.get edge.target = some value' ∧ value' ≤ value + edge.weight) ∨
      ∃ value, state.distance.get edge.source = some value ∧
        (∀ previous, state.distance.get edge.target = some previous →
          value + edge.weight < previous) ∧
        (relaxEdge state edge).ret = { state with
          distance := state.distance.set edge.target (some (value + edge.weight))
          predecessor := state.predecessor.set edge.target (some edge) } := by
  unfold relaxEdge
  split
  · simp_all
  split
  · simp_all [install]
  · dsimp only
    split <;> simp_all [install]

private theorem edge_forward {n : Nat} {edges : List (Edge n)} {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    {edge : Edge n} (he : edge ∈ edges) : order.idxOf edge.source < order.idxOf edge.target :=
  horder.2.2 _ _ (edge_toDirectedAdjacency_iff.mpr ⟨edge, he, rfl, rfl⟩)

private theorem Invariant.relax {n : Nat} {edges relaxed : List (Edge n)} {source : Fin n}
    {order : List (Fin n)} {state : Distances n} {edge : Edge n}
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (h : Invariant edges source relaxed state) (he : edge ∈ edges)
    (hle : ∀ other ∈ relaxed, order.idxOf other.source ≤ order.idxOf edge.source) :
    Invariant edges source (relaxed ++ [edge]) (relaxEdge state edge).ret := by
  have hforward := edge_forward horder he
  obtain ⟨hret, hbound⟩ | ⟨value, hs, hlt, hret⟩ := relaxEdge_cases state edge <;> rw [hret]
  · exact { h with
      predecessor := fun v e hp => ⟨by simp [(h.predecessor v e hp).1], (h.predecessor v e hp).2⟩
      bounded := by have := h.bounded; grind }
  · obtain ⟨path, hpath, hweight⟩ := h.realizes edge.source value hs
    have hrank : order.idxOf source ≤ order.idxOf edge.source := by
      have hwalk := isWeightedPath_walk hpath
      generalize path.length = length at hwalk
      clear h hpath
      induction hwalk using Relation.RelatesInSteps.head_induction_on with
      | hrefl => rfl
      | hhead head _ ih => exact (horder.2.2 _ _ head).le.trans ih
    have hz := h.source_zero
    refine ⟨h.source_field, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [get_set]
    · grind
    · have := h.source_pred_none; grind
    · intro v d hd
      split at hd
      · exact ⟨path ++ [edge], by simp_all [isWeightedPath_append_edge hpath he rfl rfl],
          by simp_all [pathWeight_append_edge]⟩
      · exact h.realizes v d hd
    · intro v d
      have := h.finite_pred v d
      split <;> simp_all
    · intro v e hp
      have := h.predecessor v e
      grind
    · intro e hmem d hd
      have := h.bounded e
      grind

private theorem run_invariant {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    Invariant edges source (order.flatMap (bucketize edges).get)
      (run edges source order horder).ret := by
  have hout (outgoing : List (Edge n)) (state : Distances n) :
      (relaxOutgoing outgoing state).ret =
        outgoing.foldl (fun s e => (relaxEdge s e).ret) state := by
    induction outgoing generalizing state with
    | nil => rfl
    | cons edge rest ih => simp [relaxOutgoing, ih]
  have hpass (vertices : List (Fin n)) (state : Distances n) :
      (pass (bucketize edges).get vertices state).ret =
        (vertices.flatMap (bucketize edges).get).foldl (fun s e => (relaxEdge s e).ret) state := by
    induction vertices generalizing state with
    | nil => rfl
    | cons vertex rest ih => simp [pass, hout, ih]
  have key (outgoing relaxed : List (Edge n)) (state : Distances n)
      (h : Invariant edges source relaxed state) (hsub : outgoing ⊆ edges)
      (hsorted : (relaxed ++ outgoing).Pairwise fun e e' =>
        order.idxOf e.source ≤ order.idxOf e'.source) :
      Invariant edges source (relaxed ++ outgoing)
        (outgoing.foldl (fun s e => (relaxEdge s e).ret) state) := by
    induction outgoing generalizing relaxed state with
    | nil => simpa using h
    | cons edge rest ih =>
        have hr := List.pairwise_append.mp hsorted
        rw [List.append_cons] at hsorted ⊢
        exact ih _ _ (h.relax horder (hsub (by simp)) fun e he => hr.2.2 e he edge (by simp))
          (fun e he => hsub (by simp [he])) hsorted
  change Invariant _ _ _ (pass (bucketize edges).get order (initialState source)).ret
  rw [hpass]
  refine key _ [] _ (initial_invariant edges source) (fun e he => ?_) ?_
  · simp_all [bucketize_eq]
  · rw [List.nil_append, ← List.flatMap_def, List.pairwise_flatMap]
    refine ⟨fun v _ => List.pairwise_of_forall_mem_list ?_, ?_⟩
    · simp_all [bucketize_eq]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij e he e' he'
      simp only [bucketize_eq, List.mem_filter, decide_eq_true_eq] at he he'
      rw [he.2, he'.2, horder.1.idxOf_getElem, horder.1.idxOf_getElem]
      exact hij.le

private theorem mem_order_flatMap {n : Nat} {edges : List (Edge n)} {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (edge : Edge n) : edge ∈ order.flatMap (bucketize edges).get ↔ edge ∈ edges := by
  simp [bucketize_eq, (order_perm horder).mem_iff]

private theorem run_path_bound {n : Nat} {edges : List (Edge n)} {source : Fin n}
    {order : List (Fin n)}
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    {start target : Fin n} {path : List (Edge n)} (hp : IsWeightedPath edges start target path)
    {value : Int} (hs : (run edges source order horder).ret.distance.get start = some value) :
    ∃ estimate, (run edges source order horder).ret.distance.get target = some estimate ∧
      estimate ≤ value + pathWeight path := by
  induction path generalizing start value with
  | nil => exact ⟨value, hp.2.2 ▸ hs, by simp [pathWeight]⟩
  | cons first rest ih =>
      obtain ⟨middle, hm, hmiddle⟩ := (run_invariant edges source order horder).bounded first
        ((mem_order_flatMap horder first).mpr (hp.1 first (by simp))) value (hp.2.2.1 ▸ hs)
      obtain ⟨estimate, ht, hrest⟩ := ih (isWeightedPath_tail hp) hm
      exact ⟨estimate, ht, by simp only [pathWeight, List.map_cons, List.sum_cons] at *; omega⟩

/-- **Finite DAG distances are path weights.** Let $E$ be a list of integer-weighted edges on $n$
vertices, $s$ a source, and $\sigma$ a topological order of the directed graph obtained from $E$ by
forgetting weights. If the one-pass relaxation from $s$ in the order $\sigma$ gives a vertex $t$
the finite distance $d$, then there is a path from $s$ to $t$ made of edge occurrences of $E$
whose edge weights sum to $d$. -/
public theorem run_distance_realized {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) (value : Int)
    (hd : (run edges source order horder).ret.distance.get target = some value) :
    ∃ path, IsWeightedPath edges source target path ∧ pathWeight path = value :=
  (run_invariant edges source order horder).realizes target value hd

/-- **The DAG shortest-path pass keeps its source.** Let $E$ be a list of integer-weighted
directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a source vertex, and
let $\sigma$ be a topological order of the directed graph obtained from $E$ by forgetting
weights. The result of the one-pass DAG shortest-path relaxation of $E$ from $s$ in the order
$\sigma$ records $s$ as its source. -/
public theorem run_source {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).ret.source = source :=
  (run_invariant edges source order horder).source_field

/-- **The DAG shortest-path pass gives the source distance zero.** Let $E$ be a list of
integer-weighted directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a
source vertex, and let $\sigma$ be a topological order of the directed graph obtained from $E$
by forgetting weights. The one-pass DAG shortest-path relaxation of $E$ from $s$ in the order
$\sigma$ ends with distance estimate $0$ at $s$.

This holds even when edges of negative weight enter $s$. -/
public theorem run_source_distance {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).ret.distance.get source = some 0 :=
  (run_invariant edges source order horder).source_zero

/-- **The source has no DAG shortest-path predecessor.** Let $E$ be a list of integer-weighted
directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a source vertex, and
let $\sigma$ be a topological order of the directed graph obtained from $E$ by forgetting
weights. The one-pass DAG shortest-path relaxation of $E$ from $s$ in the order $\sigma$ records
no predecessor edge for $s$. -/
public theorem run_source_predecessor {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order) :
    (run edges source order horder).ret.predecessor.get source = none :=
  (run_invariant edges source order horder).source_pred_none

/-- **Finite DAG distances are at most every path weight.** Let $E$ be a list of integer-weighted
edges on $n$ vertices, $s$ a source, and $\sigma$ a topological order of the directed graph
obtained from $E$ by forgetting weights. If the one-pass relaxation from $s$ in the order $\sigma$
gives a vertex $t$ the finite distance $d$, then $d \le w(p)$ for every path $p$ from $s$ to $t$
made of edge occurrences of $E$, where $w(p)$ is the sum of the weights of the edges of $p$. -/
public theorem run_distance_minimal {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) (value : Int)
    (hd : (run edges source order horder).ret.distance.get target = some value)
    (path : List (Edge n)) (hp : IsWeightedPath edges source target path) :
    value ≤ pathWeight path := by
  obtain ⟨estimate, he, hbound⟩ :=
    run_path_bound horder hp (run_source_distance edges source order horder)
  cases he.symm.trans hd
  simpa using hbound

/-- **Infinite DAG distances are exactly unreachable vertices.** Let $E$ be a list of
integer-weighted edges on $n$ vertices, $s$ a source, and $\sigma$ a topological order of the
directed graph $G$ obtained from $E$ by forgetting weights. For every vertex $t$, the one-pass
relaxation from $s$ in the order $\sigma$ leaves the distance of $t$ infinite if and only if $t$ is
not reachable from $s$ in $G$. -/
public theorem run_distance_eq_none_iff {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) :
    (run edges source order horder).ret.distance.get target = none ↔
      ¬(toDirectedAdjacency edges).Reachable source target := by
  rw [reachable_iff_exists_isWeightedPath, ← not_iff_not, not_not, ← ne_eq,
    Option.ne_none_iff_exists']
  constructor
  · rintro ⟨value, hd⟩
    exact (run_distance_realized edges source order horder target value hd).imp fun _ => And.left
  · rintro ⟨path, hp⟩
    exact (run_path_bound horder hp (run_source_distance edges source order horder)).imp
      fun _ => And.left

/-- **Predecessor edges of the DAG shortest-path pass.** Let $E$ be a list of integer-weighted
directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a source vertex, and
let $\sigma$ be a topological order of the directed graph obtained from $E$ by forgetting
weights. Suppose the one-pass DAG shortest-path relaxation of $E$ from $s$ in the order $\sigma$
records an edge occurrence $e$ from $u$ to $w$ with weight $c$ as the predecessor of a vertex
$v$. Then $e$ occurs in $E$, $w = v$, and there is an integer $d$ such that the final distance
estimate at $u$ is $d$, the final distance estimate at $v$ is $d + c$, and the position of $u$
in $\sigma$ is less than the position of $v$ in $\sigma$. -/
public theorem run_predecessor_spec {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) (edge : Edge n)
    (hp : (run edges source order horder).ret.predecessor.get target = some edge) :
    edge ∈ edges ∧ edge.target = target ∧
      ∃ value, (run edges source order horder).ret.distance.get edge.source = some value ∧
        (run edges source order horder).ret.distance.get target = some (value + edge.weight) ∧
        order.idxOf edge.source < order.idxOf target := by
  obtain ⟨he, rfl, value, hs, hd⟩ :=
    (run_invariant edges source order horder).predecessor target edge hp
  have he := (mem_order_flatMap horder edge).mp he
  exact ⟨he, rfl, value, hs, hd, edge_forward horder he⟩

/-- **Unreached vertices have no DAG shortest-path predecessor.** Let $E$ be a list of
integer-weighted directed edge occurrences on the vertices $\{0, \dots, n-1\}$, let $s$ be a
source vertex, and let $\sigma$ be a topological order of the directed graph obtained from $E$
by forgetting weights. If the one-pass DAG shortest-path relaxation of $E$ from $s$ in the
order $\sigma$ ends with an infinite distance estimate at a vertex $v$, then it records no
predecessor edge for $v$. -/
public theorem run_infinite_predecessor {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) (hd : (run edges source order horder).ret.distance.get target = none) :
    (run edges source order horder).ret.predecessor.get target = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun edge hp => by
    obtain ⟨-, -, _, -, hd'⟩ :=
      (run_invariant edges source order horder).predecessor target edge hp
    simp [hd] at hd'

/-- **Finite non-source vertices have predecessors.** Let $E$ be a list of integer-weighted edges on
$n$ vertices, $s$ a source, and $\sigma$ a topological order of the directed graph obtained from $E$
by forgetting weights. If the one-pass relaxation from $s$ in the order $\sigma$ gives a vertex
$t \ne s$ a finite distance, then it records a predecessor edge for $t$. -/
public theorem run_finite_predecessor {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (order : List (Fin n))
    (horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order)
    (target : Fin n) (value : Int)
    (hd : (run edges source order horder).ret.distance.get target = some value)
    (hne : target ≠ source) : ∃ edge, (run edges source order horder).ret.predecessor.get target =
      some edge := (run_invariant edges source order horder).finite_pred target value hd hne

/-- **Successful output of DAG shortest paths.** For a list $E$ of integer-weighted edges on $n$
vertices, a source $s$, and a distance record $D$, the DAG shortest-path algorithm on $E$ from $s$
returns $D$ if and only if there is a topological order $\sigma$ of the directed graph obtained
from $E$ by forgetting weights such that Kahn's topological sort of that graph succeeds with
$\sigma$ and $D$ is the result of the one-pass relaxation from $s$ in the order $\sigma$. -/
public theorem dagShortestPaths_eq_ok_iff {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (result : Distances n) :
    (dagShortestPaths edges source).ret = .ok result ↔
      ∃ order, ∃ horder : TopologicalSort.IsTopologicalOrder (toDirectedAdjacency edges) order,
        TopologicalSort.sort (toDirectedAdjacency edges) = .success order ∧
        result = (run edges source order horder).ret := by
  unfold dagShortestPaths
  dsimp only
  rw [bucketGraph_eq]
  split
  · rename_i order hs
    refine ⟨fun h => ⟨order, TopologicalSort.success_isTopologicalOrder _ _ hs, hs,
      (Except.ok.inj h).symm⟩, ?_⟩
    rintro ⟨other, horder, ho, rfl⟩
    cases ho.symm.trans hs
    rfl
  · rename_i hs
    simp [hs]

/-- **Failure output of DAG shortest paths.** For a list $E$ of integer-weighted edges on $n$
vertices, a source $s$, and lists $P$ and $R$ of vertices, the DAG shortest-path algorithm on $E$
from $s$ returns the error $(P, R)$ if and only if Kahn's topological sort of the directed graph
obtained from $E$ by forgetting weights fails after processing $P$ and leaving $R$. -/
public theorem dagShortestPaths_eq_error_iff {n : Nat} (edges : List (Edge n)) (source : Fin n)
    (processed remaining : List (Fin n)) :
    (dagShortestPaths edges source).ret = .error (processed, remaining) ↔
      TopologicalSort.sort (toDirectedAdjacency edges) = .failure processed remaining := by
  unfold dagShortestPaths
  dsimp only
  rw [bucketGraph_eq]
  split <;> rename_i hs <;> simp [hs]

end Cslib.Algorithms.Lean.DAGShortestPaths
