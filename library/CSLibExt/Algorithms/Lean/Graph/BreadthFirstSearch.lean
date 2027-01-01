/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import CSLibExt.Algorithms.Lean.DataStructures.Queue.Semantics

import Mathlib.Data.List.Sort
import Std.Data.HashMap.Lemmas

/-!
# Executable breadth-first search on ordered finite directed graphs

This file implements `CLASSIC-CS-BFS-CONTRACT-v1`.

Forward clause map: `DirectedAdjacency V` certifies a finite duplicate-free
vertex enumeration and supplies ordered adjacency lists. `DirectedAdjacency.Walk`
is CSLib's canonical exact-step relation over adjacency-list edge membership, and
`DirectedAdjacency.Reachable` is its reflexive-transitive closure.
`bfs` uses a `Std.Queue` worklist and a `Std.HashMap` for discovered vertices and
distances. Neighbors are examined left-to-right, marked immediately, and enqueued
once. Processed entries are consed to a reversed list and reversed once at the end.
Thus the executable traversal performs expected
`O(V + ∑ v, (g.adjacency v).length)` work under the standard hash-map cost
model: adjacency lists may contain repeated entries (the semantic `Edge`
relation collapses duplicates via list membership), and every list entry is
scanned, so the bound is measured against total adjacency-list length rather
than the number of distinct semantic edges. `BFSResult.distance` counts edges
and `BFSResult.order` is the resulting first-discovery order.

Reverse clause map: `distance_present_iff_reachable` and
`order_mem_iff_reachable` characterize the two observable outputs;
`order_nodup` proves immediate marking prevents repeated discovery;
`distance_eq_some_iff_shortest` states exact-walk existence and minimality;
`source_distance` fixes the zero-edge convention; and
`order_distances_nondecreasing` is the FIFO layer-order theorem.  The importing
tests check the empty representation, duplicate/self edges, cycles,
disconnection, left-to-right adjacency order, and a graph that distinguishes
FIFO BFS from depth-first search.

Thus adjacency is directed, neighbor order affects only first-discovery order,
and shortest distance is the minimum number of edges. Empty vertex types allow
a graph value but no BFS source.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

universe u

open DirectedAdjacency

namespace BreadthFirstSearch

section Model

variable {V : Type u} [BEq V] [LawfulBEq V]

private abbrev Entry (V : Type u) := V × Nat

-- The processed entries, latest first, and the queued entries.
private abbrev ModelState (V : Type u) := List (Entry V) × List (Entry V)

private def ModelState.entries (st : ModelState V) : List (Entry V) :=
  st.1.reverse ++ st.2

private def fresh (seen : List V) : List V → List V
  | [] => []
  | v :: rest =>
      if v ∈ seen then fresh seen rest else v :: fresh (seen ++ [v]) rest

private theorem fresh_append_nodup {seen neighbors : List V}
    (h : seen.Nodup) : (seen ++ fresh seen neighbors).Nodup := by
  induction neighbors generalizing seen with
  | nil => simpa [fresh] using h
  | cons v rest ih =>
      by_cases hv : v ∈ seen
      · simpa [fresh, hv] using ih h
      · simpa [fresh, hv] using ih (List.nodup_append.mpr ⟨h, List.nodup_singleton v, by
          rintro a ha b hb rfl
          exact hv (List.mem_singleton.mp hb ▸ ha)⟩)

/-- A vertex lies in `fresh seen neighbors` exactly when it lies in `neighbors` and not in
`seen`. -/
private theorem mem_fresh_iff {seen neighbors : List V} {v : V} :
    v ∈ fresh seen neighbors ↔ v ∈ neighbors ∧ v ∉ seen := by
  induction neighbors generalizing seen with
  | nil => simp [fresh]
  | cons u rest ih =>
      by_cases hvu : v = u
      · subst hvu
        by_cases hv : v ∈ seen <;> simp [fresh, hv, ih]
      · by_cases hu : u ∈ seen <;> simp [fresh, hu, hvu, ih]

private def modelScan (neighbors : List V) (d : Nat) (st : ModelState V) : ModelState V :=
  neighbors.foldl (fun state vertex =>
    if (state.entries.map Prod.fst).contains vertex then state
    else (state.1, state.2 ++ [(vertex, d + 1)])) st

private theorem modelScan_eq (neighbors : List V) (d : Nat) (st : ModelState V) :
    modelScan neighbors d st =
      (st.1, st.2 ++ (fresh (st.entries.map Prod.fst) neighbors).map (·, d + 1)) := by
  induction neighbors generalizing st with
  | nil => simp [modelScan, fresh]
  | cons vertex rest ih =>
      rw [modelScan, List.foldl_cons, ← modelScan, ih]
      by_cases hv : vertex ∈ st.entries.map Prod.fst
      · simp only [List.contains_iff_mem.mpr hv, ↓reduceIte, fresh, hv]
      · simp only [mt List.contains_iff_mem.mp hv, ↓reduceIte, fresh, hv]
        simp [ModelState.entries]

private def modelStep (g : DirectedAdjacency V) (st : ModelState V) : ModelState V :=
  match st.2 with
  | [] => st
  | entry :: queue => modelScan (g.adjacency entry.1) entry.2 (entry :: st.1, queue)

private def modelRun (g : DirectedAdjacency V) (s : V) (rounds : List V) : ModelState V :=
  rounds.foldr (fun _ state => modelStep g state) ([], [(s, 0)])

private def modelFinal (g : DirectedAdjacency V) (s : V) : ModelState V :=
  modelRun g s g.vertices

private structure Invariant (g : DirectedAdjacency V) (s : V) (st : ModelState V) : Prop where
  nodup : (st.entries.map Prod.fst).Nodup
  walks : ∀ e ∈ st.entries, Walk g e.2 s e.1
  sorted : st.entries.Pairwise (·.2 ≤ ·.2)
  layered : ∀ e ∈ st.2, ∀ f ∈ st.2, e.2 ≤ f.2 + 1
  closed : ∀ e ∈ st.1, ∀ v ∈ g.adjacency e.1, ∃ d, (v, d) ∈ st.entries ∧ d ≤ e.2 + 1
  source : (s, 0) ∈ st.entries

private theorem Invariant.step {g : DirectedAdjacency V} {s : V} {st : ModelState V}
    (hi : Invariant g s st) : Invariant g s (modelStep g st) := by
  obtain ⟨done, _ | ⟨⟨u, d⟩, queue⟩⟩ := st
  · exact hi
  obtain ⟨nodup, walks, sorted, layered, closed, source⟩ := hi
  set entries := ModelState.entries (done, (u, d) :: queue) with entries_def
  let new := (fresh (entries.map Prod.fst) (g.adjacency u)).map (·, d + 1)
  have out_eq : modelStep g (done, (u, d) :: queue) = ((u, d) :: done, queue ++ new) := by
    simp [modelStep, modelScan_eq, new, entries_def, ModelState.entries]
  have out_entries : ModelState.entries ((u, d) :: done, queue ++ new) = entries ++ new := by
    simp [entries_def, ModelState.entries]
  have new_eq : ∀ e ∈ new, e.2 = d + 1 ∧ e.1 ∈ g.adjacency u := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, (mem_fresh_iff.mp hv).1⟩
  have order := List.pairwise_append.mp sorted
  have upper : ∀ e ∈ entries, e.2 ≤ d + 1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (order.2.2 e he (u, d) (by simp)).trans (Nat.le_succ d)
    · exact layered e he (u, d) (by simp)
  have lower : ∀ e ∈ queue, d ≤ e.2 := (List.pairwise_cons.mp order.2.1).1
  have front : (u, d) ∈ entries := by simp [entries_def, ModelState.entries]
  rw [out_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [out_entries]
  · simpa [new, Function.comp_def] using fresh_append_nodup nodup
  · refine List.forall_mem_append.mpr ⟨walks, fun e he => ?_⟩
    rw [(new_eq e he).1]
    exact Relation.RelatesInSteps.tail _ _ _ _ (walks _ front) (new_eq e he).2
  · refine List.pairwise_append.mpr ⟨sorted, ?_, fun a ha b hb => ?_⟩
    · exact List.pairwise_of_forall_mem_list fun a ha b hb => by
        rw [(new_eq a ha).1, (new_eq b hb).1]
    · rw [(new_eq b hb).1]
      exact upper a ha
  · intro e he f hf
    have : e.2 ≤ d + 1 := by
      rcases List.mem_append.mp he with he | he
      · exact layered e (List.mem_cons_of_mem _ he) (u, d) (by simp)
      · exact (new_eq e he).1.le
    have : d ≤ f.2 := by
      rcases List.mem_append.mp hf with hf | hf
      · exact lower f hf
      · exact (Nat.le_succ d).trans_eq (new_eq f hf).1.symm
    omega
  · rintro e he v hv
    rcases List.mem_cons.mp he with rfl | he
    · by_cases seen : v ∈ entries.map Prod.fst
      · obtain ⟨⟨_, dv⟩, hdv, rfl⟩ := List.mem_map.mp seen
        exact ⟨dv, List.mem_append_left _ hdv, upper _ hdv⟩
      · exact ⟨d + 1, List.mem_append_right _
          (List.mem_map.mpr ⟨v, mem_fresh_iff.mpr ⟨hv, seen⟩, rfl⟩), le_rfl⟩
    · obtain ⟨dv, hdv, hle⟩ := closed e he v hv
      exact ⟨dv, List.mem_append_left _ hdv, hle⟩
  · exact List.mem_append_left _ source

private theorem run_invariant (g : DirectedAdjacency V) (s : V) (rounds : List V) :
    Invariant g s (modelRun g s rounds) := by
  induction rounds with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [modelRun, ModelState.entries]
  | cons _ _ ih => exact ih.step

private theorem run_length {g : DirectedAdjacency V} {s : V} {rounds : List V}
    (hne : (modelRun g s rounds).2 ≠ []) : (modelRun g s rounds).1.length = rounds.length := by
  induction rounds with
  | nil => rfl
  | cons round rounds ih =>
      change (modelStep g (modelRun g s rounds)).2 ≠ [] at hne
      change (modelStep g (modelRun g s rounds)).1.length = rounds.length + 1
      cases hq : (modelRun g s rounds).2 with
      | nil => simp [modelStep, hq] at hne
      | cons entry queue => simp [modelStep, hq, modelScan_eq, ih (by simp [hq])]

private theorem final_invariant (g : DirectedAdjacency V) (s : V) :
    Invariant g s (modelFinal g s) :=
  run_invariant g s g.vertices

private theorem final_queue_empty (g : DirectedAdjacency V) (s : V) : (modelFinal g s).2 = [] := by
  by_contra hne
  have hlen : (modelFinal g s).1.length = g.vertices.length := run_length hne
  have hcard := (final_invariant g s).nodup.length_le_of_subset
    (List.subset_def.2 fun {vertex} _ => g.vertices_complete vertex)
  have hpos := List.length_pos_of_ne_nil hne
  simp only [ModelState.entries, List.length_map, List.length_append, List.length_reverse] at hcard
  omega

private theorem final_entries (g : DirectedAdjacency V) (s : V) :
    (modelFinal g s).entries = (modelFinal g s).1.reverse := by
  simp [ModelState.entries, final_queue_empty]

/-- For vertices with a lawful Boolean equality test, in the final state of the list model, if
`(u, du)` is an entry and `v` is in the adjacency list of `u`, then `v` has an entry `(v, dv)`
with `dv ≤ du + 1`. -/
private theorem final_closed (g : DirectedAdjacency V) (s : V) {u v : V} {du : Nat}
    (hu : (u, du) ∈ (modelFinal g s).entries) (hedge : v ∈ g.adjacency u) :
    ∃ dv, (v, dv) ∈ (modelFinal g s).entries ∧ dv ≤ du + 1 := by
  rw [final_entries, List.mem_reverse] at hu
  exact (final_invariant g s).closed (u, du) hu v hedge

private theorem final_entry_iff_reachable (g : DirectedAdjacency V) (s v : V) :
    (∃ d, (v, d) ∈ (modelFinal g s).entries) ↔ g.Reachable s v := by
  rw [reachable_iff_exists_walk]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (final_invariant g s).walks (v, d) hd⟩
  · rintro ⟨k, hw⟩
    induction hw with
    | refl => exact ⟨0, (final_invariant g s).source⟩
    | tail u v k hu hedge ih =>
        obtain ⟨du, hdu⟩ := ih
        obtain ⟨dv, hdv, _⟩ := final_closed g s hdu hedge
        exact ⟨dv, hdv⟩

omit [BEq V] [LawfulBEq V] in
private theorem entry_distance_unique {es : List (Entry V)}
    (hn : (es.map Prod.fst).Nodup) {v : V} {d₁ d₂ : Nat}
    (h₁ : (v, d₁) ∈ es) (h₂ : (v, d₂) ∈ es) : d₁ = d₂ :=
  congrArg Prod.snd (List.inj_on_of_nodup_map hn h₁ h₂ rfl)

private theorem final_distance_le_walk (g : DirectedAdjacency V) (s v : V)
    {d k : Nat} (hd : (v, d) ∈ (modelFinal g s).entries) (hw : Walk g k s v) :
    d ≤ k := by
  induction hw generalizing d with
  | refl => exact (entry_distance_unique (final_invariant g s).nodup hd
      (final_invariant g s).source).le
  | tail u v k hu hedge ih =>
      obtain ⟨du, hdu⟩ := (final_entry_iff_reachable g s u).2
        (reachable_iff_exists_walk.mpr ⟨k, hu⟩)
      obtain ⟨dv, hdv, htri⟩ := final_closed g s hdu hedge
      rw [entry_distance_unique (final_invariant g s).nodup hd hdv]
      exact htri.trans (Nat.succ_le_succ (ih hdu))

private theorem findDistance_eq_some_iff {entries : List (Entry V)}
    (nodup : (entries.map Prod.fst).Nodup) (v : V) (d : Nat) :
    ((entries.find? fun entry => entry.1 == v).map Prod.snd = some d) ↔
      (v, d) ∈ entries := by
  constructor
  · intro found
    obtain ⟨entry, first, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain rfl : entry.1 = v := by simpa using List.find?_some first
    exact List.mem_of_find?_eq_some first
  · intro member
    cases found : entries.find? fun entry => entry.1 == v with
    | none => simpa using List.find?_eq_none.mp found _ member
    | some entry =>
        have same : entry.1 = v := by simpa using List.find?_some found
        rw [← List.inj_on_of_nodup_map nodup member (List.mem_of_find?_eq_some found) same.symm]
        rfl

end Model

variable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]

/-- **Result of breadth-first search.** A breadth-first search result on a vertex type $V$
consists of a distance function, assigning to each vertex either a natural number or none,
and a list of vertices. They are meant to record the shortest distance from the source (none
when the vertex is unreachable) and the vertices in first-discovery order. -/
structure BFSResult (V : Type u) where
  /-- The shortest distance from the source, or `none` when unreachable. -/
  distance : V → Option Nat
  /-- Vertices in first-discovery order. -/
  order : List (V)

/-- **List model of breadth-first search.** Given a finite directed graph $G$ with ordered
adjacency lists and a source vertex $s$, the list model keeps a list of processed pairs and a
queue of pairs $(v, d)$ of a vertex and a distance, starting with no processed pairs and the
queue $[(s, 0)]$. It performs one round per vertex of $G$: if the queue is empty, nothing
changes; otherwise the front pair $(u, d)$ is removed from the queue and recorded as processed,
and then each entry $w$ of the adjacency list of $u$, from left to right, is appended to the
queue as $(w, d + 1)$ unless $w$ already occurs in a processed or queued pair. The reported
distance of a vertex $v$ is the distance in the first pair for $v$ in the list of processed pairs
in processing order followed by the queue, or none if there is no such pair; the reported order
lists the processed vertices in processing order.

The model can be evaluated by kernel reduction, which is used to check concrete results. -/
def bfsModel (g : DirectedAdjacency V) (s : V) : BFSResult V :=
  let initial : List (V × Nat) × List (V × Nat) := ([], [(s, 0)])
  let final := g.vertices.foldr (fun _ state =>
    match state.2 with
    | [] => state
    | entry :: queue =>
        (g.adjacency entry.1).foldl (fun state vertex =>
          if ((state.1.reverse ++ state.2).map Prod.fst).contains vertex then state
          else (state.1, state.2 ++ [(vertex, entry.2 + 1)]))
          (entry :: state.1, queue)) initial
  let entries := final.1.reverse ++ final.2
  { distance := fun v => (entries.find? fun entry => entry.1 == v).map Prod.snd
    order := final.1.reverse.map Prod.fst }

/-- **Breadth-first search.** Given a finite directed graph $G$ with ordered adjacency lists and a
source vertex $s$, breadth-first search keeps a FIFO queue of pairs $(v, d)$ of a vertex and a
distance and a table of discovered vertices with their distances, starting with the queue
$[(s, 0)]$ and $s$ discovered at distance $0$. It performs one round per vertex of $G$: if the
queue is empty, nothing changes; otherwise it dequeues the front pair $(u, d)$, records $u$ as
processed, and scans the adjacency list of $u$ from left to right, enqueueing each entry $w$ that
is not yet discovered as $(w, d + 1)$ and discovering it at distance $d + 1$. The result reports
for each vertex its discovered distance, or none if it was never discovered, and lists the
processed vertices in processing order.

The table is a hash map, so the search runs in expected time linear in the number of vertices
plus the total length of the adjacency lists. -/
def bfs (g : DirectedAdjacency V) (s : V) : BFSResult V :=
  let initial : List (V × Nat) × (Std.Queue (V × Nat) × Std.HashMap V Nat) :=
    ([], ((Std.Queue.empty : Std.Queue (V × Nat)).enqueue (s, 0),
      (Std.HashMap.emptyWithCapacity 1).insert s 0))
  let final := Nat.fold g.vertices.length (fun _ _ state =>
    match state.2.1.dequeue? with
    | none => state
    | some (entry, queue) =>
        (g.adjacency entry.1).foldl (fun state vertex =>
          if state.2.2.contains vertex then state
          else (state.1,
            (state.2.1.enqueue (vertex, entry.2 + 1),
              state.2.2.insert vertex (entry.2 + 1))))
          (entry :: state.1, (queue, state.2.2))) initial
  { distance := fun v => final.2.2[v]?
    order := final.1.reverse.map Prod.fst }

-- The processed entries, the queue and the table of the executable search represent a model state.
private def Matches (st : List (Entry V) × (Std.Queue (Entry V) × Std.HashMap V Nat))
    (model : ModelState V) : Prop :=
  st.1 = model.1 ∧ Queue.contents st.2.1 = model.2 ∧
    ∀ v d, st.2.2[v]? = some d ↔ (v, d) ∈ model.entries

private theorem Matches.contains {st : List (Entry V) × (Std.Queue (Entry V) × Std.HashMap V Nat)}
    {model : ModelState V} (hm : Matches st model) (v : V) :
    st.2.2.contains v = (model.entries.map Prod.fst).contains v := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashMap.contains_eq_isSome_getElem?,
    Option.isSome_iff_exists]
  simp [hm.2.2]

private theorem Matches.scan (neighbors : List V) (d : Nat)
    {st : List (Entry V) × (Std.Queue (Entry V) × Std.HashMap V Nat)} {model : ModelState V}
    (hm : Matches st model) :
    Matches (neighbors.foldl (fun state vertex =>
      if state.2.2.contains vertex then state
      else (state.1, (state.2.1.enqueue (vertex, d + 1), state.2.2.insert vertex (d + 1)))) st)
      (modelScan neighbors d model) := by
  induction neighbors generalizing st model with
  | nil => exact hm
  | cons v rest ih =>
      rw [List.foldl_cons, modelScan, List.foldl_cons, ← modelScan]
      refine ih ?_
      rw [hm.contains]
      split
      · exact hm
      · rename_i absent
        obtain ⟨order, queue, table⟩ := hm
        refine ⟨order, by simp [queue], fun w k => ?_⟩
        have : ModelState.entries (model.1, model.2 ++ [(v, d + 1)]) =
            model.entries ++ [(v, d + 1)] := by simp [ModelState.entries]
        rw [this, Std.HashMap.getElem?_insert, List.mem_append, List.mem_singleton, ← table]
        by_cases h : v = w
        · subst w
          have : st.2.2[v]? ≠ some k := fun he => absent
            (List.contains_iff_mem.mpr (List.mem_map_of_mem ((table v k).mp he)))
          simp [this, eq_comm]
        · simp [h, Ne.symm h]

private theorem bfs_matches (g : DirectedAdjacency V) (s : V) :
    ∃ st, Matches st (modelFinal g s) ∧
      bfs g s = { distance := fun v => st.2.2[v]?, order := st.1.reverse.map Prod.fst } := by
  refine ⟨_, ?_, rfl⟩
  unfold modelFinal
  induction g.vertices with
  | nil =>
      rw [List.length_nil, Nat.fold_zero]
      refine ⟨rfl, by simp [modelRun], fun v d => ?_⟩
      rw [Std.HashMap.getElem?_insert]
      by_cases h : s = v
      · simp [modelRun, ModelState.entries, h, eq_comm (a := d)]
      · simp [modelRun, ModelState.entries, h, Ne.symm h]
  | cons vertex rest ih =>
      rw [List.length_cons, Nat.fold_succ, modelRun, List.foldr_cons, ← modelRun]
      generalize Nat.fold rest.length _ _ = st at ih ⊢
      generalize modelRun g s rest = model at ih ⊢
      obtain ⟨order, queue, table⟩ := ih
      cases hq : st.2.1.dequeue? with
      | none =>
          have hcontents := (Queue.dequeue?_eq_none_iff st.2.1).mp hq
          rw [modelStep, ← queue, hcontents]
          exact ⟨order, queue, table⟩
      | some result =>
          have hcontents := Queue.contents_eq_cons_of_dequeue?_eq_some hq
          rw [modelStep, ← queue, hcontents]
          refine Matches.scan _ _ ⟨congrArg _ order, rfl, fun v d => (table v d).trans ?_⟩
          simp [ModelState.entries, ← queue, hcontents]

private theorem bfs_distance {g : DirectedAdjacency V} {s v : V} {d : Nat} :
    (bfs g s).distance v = some d ↔ (v, d) ∈ (modelFinal g s).entries := by
  obtain ⟨st, hm, eq⟩ := bfs_matches g s
  rw [eq]
  exact hm.2.2 v d

private theorem bfs_order (g : DirectedAdjacency V) (s : V) :
    (bfs g s).order = (modelFinal g s).entries.map Prod.fst := by
  obtain ⟨st, hm, eq⟩ := bfs_matches g s
  rw [eq, final_entries, hm.1]

/-- **The executable BFS agrees with the list model.** Let the vertices be hashable, with a Boolean
equality test that agrees with equality. For every finite directed graph $G$ with ordered adjacency
lists and every source vertex $s$, the result of the executable breadth-first search from $s$ equals
the result of the list model of breadth-first search from $s$: both report the same distance (or
none) for every vertex and the same first-discovery order. -/
theorem bfs_eq_bfsModel (g : DirectedAdjacency V) (s : V) :
    bfs g s = bfsModel g s := by
  have distances : (bfs g s).distance = (bfsModel g s).distance := by
    funext v
    refine Option.ext fun d => bfs_distance.trans ?_
    exact (findDistance_eq_some_iff (final_invariant g s).nodup v d).symm
  have orders : (bfs g s).order = (bfsModel g s).order :=
    (bfs_order g s).trans (congrArg _ (final_entries g s))
  calc
    bfs g s = ⟨(bfs g s).distance, (bfs g s).order⟩ := rfl
    _ = bfsModel g s := by rw [distances, orders]

/-- **Breadth-first search on the vertices $0, \dots, n-1$.** Given a natural number $n$, an
adjacency function assigning to each vertex $i < n$ an ordered list of vertices among
$0, \dots, n-1$, and a source vertex $s < n$, this is the result of breadth-first search from $s$
on the finite directed graph with vertex enumeration $0, 1, \dots, n-1$ and these adjacency
lists. -/
def bfsFin {n : Nat} (adjacency : Fin n → List (Fin n)) (source : Fin n) :
    BFSResult (Fin n) :=
  bfs
    { vertices := List.finRange n
      vertices_nodup := List.nodup_finRange n
      vertices_complete := List.mem_finRange
      adjacency }
    source

/-- **BFS reports a distance exactly for the reachable vertices.** For every finite directed graph
$G$ with ordered adjacency lists and all vertices $s$ and $v$, breadth-first search from $s$
reports some distance for $v$ (rather than none) if and only if $v$ is reachable from $s$
in $G$. -/
theorem distance_present_iff_reachable (g : DirectedAdjacency V) (s v : V) :
    (∃ d, (bfs g s).distance v = some d) ↔ g.Reachable s v := by
  simp only [bfs_distance, final_entry_iff_reachable]

/-- **BFS lists exactly the reachable vertices.** For every finite directed graph $G$ with ordered
adjacency lists and all vertices $s$ and $v$, the vertex $v$ occurs in the first-discovery order
of breadth-first search from $s$ if and only if $v$ is reachable from $s$ in $G$. -/
theorem order_mem_iff_reachable (g : DirectedAdjacency V) (s v : V) :
    v ∈ (bfs g s).order ↔ g.Reachable s v := by
  rw [bfs_order, ← final_entry_iff_reachable]
  simp

/-- **BFS discovers each vertex at most once.** For every finite directed graph $G$ with ordered
adjacency lists and every vertex $s$, no vertex occurs twice in the first-discovery order of
breadth-first search from $s$. -/
theorem order_nodup (g : DirectedAdjacency V) (s : V) :
    (bfs g s).order.Nodup := by
  rw [bfs_order]
  exact (final_invariant g s).nodup

/-- **BFS reports exactly the shortest walk length.** For every finite directed graph $G$ with
ordered adjacency lists, all vertices $s$ and $v$, and every natural number $d$, breadth-first
search from $s$ reports distance $d$ for $v$ if and only if there is a walk of exactly $d$ edges
from $s$ to $v$ in $G$ and $d \le k$ for every natural number $k$ such that there is a walk of
exactly $k$ edges from $s$ to $v$. -/
theorem distance_eq_some_iff_shortest (g : DirectedAdjacency V) (s v : V) (d : Nat) :
    (bfs g s).distance v = some d ↔
      Walk g d s v ∧ ∀ k, Walk g k s v → d ≤ k := by
  rw [bfs_distance]
  constructor
  · exact fun hd =>
      ⟨(final_invariant g s).walks (v, d) hd, fun k => final_distance_le_walk g s v hd⟩
  · rintro ⟨hwalk, hminimal⟩
    obtain ⟨dv, hdv⟩ := (final_entry_iff_reachable g s v).2
      (reachable_iff_exists_walk.mpr ⟨d, hwalk⟩)
    rwa [Nat.le_antisymm (hminimal dv ((final_invariant g s).walks (v, dv) hdv))
      (final_distance_le_walk g s v hdv hwalk)]

/-- **Breadth-first search places the source at distance zero.** For every finite directed graph
$G$ given by ordered adjacency lists and every vertex $s$ of $G$, breadth-first search in $G$
from $s$ reports a distance for $s$ itself, and that distance is $0$ edges. -/
theorem source_distance (g : DirectedAdjacency V) (s : V) :
    (bfs g s).distance s = some 0 :=
  bfs_distance.mpr (final_invariant g s).source

/-- **BFS discovers vertices in nondecreasing distance.** For every finite directed graph $G$ with
ordered adjacency lists and every vertex $s$, the distances reported by breadth-first search
from $s$, listed along its first-discovery order, form a nondecreasing sequence, where a vertex
without a reported distance counts as $0$. -/
theorem order_distances_nondecreasing (g : DirectedAdjacency V) (s : V) :
    (((bfs g s).order.map fun v => (bfs g s).distance v |>.getD 0).Pairwise (· ≤ ·)) := by
  rw [bfs_order, List.map_map, List.pairwise_map]
  refine (final_invariant g s).sorted.imp_of_mem fun {a b} ha hb hle => ?_
  simpa [bfs_distance.mpr ha, bfs_distance.mpr hb] using hle

end BreadthFirstSearch

end Cslib.Algorithms.Lean
