/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Prim.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Log

import all CSLibExt.Algorithms.Lean.Graph.Prim.Basic
import all CSLibExt.Algorithms.Lean.Graph.Prim.QueueInvariants
import CSLibExt.Algorithms.Lean.DataStructures.IndexedMinQueue
import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Sym.Sym2

/-!
# Same-execution Prim heap and graph event bounds

Adapted from CLRS, fourth edition, section 21.2, Prim's algorithm.
Proofs and executable code authored with Codex under Adam Kiezun's authorization.
-/

open Cslib.Algorithms.Lean

namespace Cslib.Algorithms.Lean.Prim

open Cslib.Algorithms.Lean.IndexedMinQueue
open scoped BigOperators

universe u

variable {W : Type u} [LinearOrder W] {n : Nat}

-- Per-event bound for insert, decreaseKey and extractMin on a heap of size at most n.
private def opCost (n : Nat) : Nat := 20 * (Nat.log2 (n + 1) + 1)

private lemma op_le (q : IndexedMinQueue W n) {t : Nat}
    (ht : t ≤ opCost q.heap.data.size) : t ≤ opCost n := by
  have hl : Nat.log2 (q.heap.data.size + 1) ≤ Nat.log2 (n + 1) := by
    simpa only [Nat.log2_eq_log_two] using
      Nat.log_monotone (Nat.add_le_add_right q.capacity 1)
  exact ht.trans (Nat.mul_le_mul_left 20 (Nat.add_le_add_right hl 1))

private lemma initQueue_cost [Zero W] (root : Fin n) (vs : List (Fin n))
    (q : IndexedMinQueue W n) (c : Fin 5) :
    (initQueue root vs q).time.2 = (0, 0) ∧
      (initQueue root vs q).time.1 c ≤ vs.length * opCost n := by
  induction vs generalizing q with
  | nil => exact ⟨rfl, by simp [initQueue]⟩
  | cons v vs ih =>
    have ht := op_le q (insert_time q v (if v = root then ((0 : W) : WithTop W) else ⊤) c)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    cases hins : (insert q v (if v = root then ((0 : W) : WithTop W) else ⊤)).ret with
    | none =>
      simp only [initQueue, TimeM.time_bind, liftHeap, hins]
      exact ⟨rfl, ht.trans (Nat.le_add_left ..)⟩
    | some q' =>
      simp only [initQueue, TimeM.time_bind, liftHeap, hins, Prod.snd_add, Prod.fst_add, (ih q').1]
      exact ⟨rfl, (Nat.add_le_add ht (ih q').2).trans_eq (Nat.add_comm ..)⟩

private lemma scan_cost (weight : Sym2 (Fin n) → W) (current : Fin n) (vs : List (Fin n))
    (state : State W n) (c : Fin 5) :
    (scan weight current vs state).time.2.1 = vs.length ∧
      (scan weight current vs state).time.1 c ≤ vs.length * (opCost n + 1) := by
  induction vs generalizing state with
  | nil => simp [scan]
  | cons v vs ih =>
    have hm : (Cslib.Algorithms.Lean.IndexedMinQueue.member state.queue v).time c ≤ 1 := by
      by_cases hc : c = 2 <;> simp [member_time, hc]
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    by_cases hlive : (Cslib.Algorithms.Lean.IndexedMinQueue.member state.queue v).ret = true
    · by_cases hlt : (weight (Sym2.mk current v) : WithTop W) < queueKey state.queue v
      · obtain ⟨q', hd⟩ := decrease_succeeds state.queue v _ hlive hlt
        have ht := op_le state.queue (decreaseKey_time state.queue v (weight (Sym2.mk current v)) c)
        obtain ⟨hi, hh⟩ :=
          ih { state with queue := q', parent := state.parent.set v (some current) }
        simp [scan, TimeM.bind, liftHeap, hlive, hlt, hd, hi]
        omega
      · obtain ⟨hi, hh⟩ := ih state
        simp [scan, TimeM.bind, liftHeap, hlive, hlt, hi]
        omega
    · obtain ⟨hi, hh⟩ := ih state
      simp [scan, TimeM.bind, liftHeap, hlive, hi]
      omega

private lemma loop_cost (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (fuel : Nat) (state : State W n) (c : Fin 5) :
    let run := loop graph weight fuel state
    run.time.2.1 + (state.extracted.map (fun entry => (graph.adjacency entry.2).length)).sum =
        (run.ret.extracted.map (fun entry => (graph.adjacency entry.2).length)).sum ∧
      run.time.2.2 ≤ run.time.2.1 ∧
      run.time.1 c ≤ fuel * opCost n + run.time.2.1 * (opCost n + 1) := by
  induction fuel generalizing state with
  | zero => simp [loop]
  | succ fuel ih =>
    have ht := op_le state.queue (extractMin_time state.queue c)
    cases hex : (extractMin state.queue).ret with
    | none =>
      simp [loop, liftHeap, hex, Nat.add_mul]
      omega
    | some pair =>
      rcases pair with ⟨entry, q'⟩
      let v := (ofLex entry).2
      let start := { state with queue := q', extracted := ofLex entry :: state.extracted }
      obtain ⟨hscan, hscanHeap⟩ := scan_cost weight v (graph.adjacency v) start c
      have hscanTests := scan_tests_le weight v (graph.adjacency v) start
      obtain ⟨hsum, htests, hheap⟩ := ih (scan weight v (graph.adjacency v) start).ret
      rw [scan_extracted, List.map_cons, List.sum_cons] at hsum
      dsimp only [v, start] at *
      simp only [loop, TimeM.time_bind, TimeM.ret_bind, liftHeap, hex, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Nat.zero_add, hscan, Nat.add_mul, Nat.one_mul]
      omega

private lemma worker_cost [Zero W] (graph : DirectedAdjacency (Fin n))
    (weight : Sym2 (Fin n) → W) (root : Fin n) (c : Fin 5) :
    let a := (graph.vertices.map (fun v => (graph.adjacency v).length)).sum
    let run := worker graph weight root
    run.time.2.1 = a ∧ run.time.2.2 ≤ a ∧
      run.time.1 c ≤ 20 * (2 * n + a) * (Nat.log2 (n + 1) + 1) + a := by
  obtain ⟨hzero, hinit⟩ := initQueue_cost root graph.vertices (empty (W := W) n) c
  obtain ⟨hsum, htests, hheap⟩ := loop_cost graph weight n
    ⟨(initQueue (W := W) root graph.vertices (empty n)).ret, Vector.replicate n none, []⟩ c
  have hp := prim_extracted_once graph weight root
  have hperm : ((worker graph weight root).ret.extracted.map Prod.snd).Perm graph.vertices :=
    (List.perm_ext_iff_of_nodup hp.1 graph.vertices_nodup).mpr fun w =>
      iff_of_true (hp.2 w) (graph.vertices_complete w)
  have ha := (hperm.map (fun v => (graph.adjacency v).length)).sum_eq
  rw [List.map_map] at ha
  rw [vertices_length graph] at hinit
  simp only [worker, TimeM.time_bind, TimeM.ret_bind, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    hzero, Nat.zero_add] at ha ⊢
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
  have hinspections := hsum.trans ha
  refine ⟨hinspections, htests.trans_eq hinspections, (Nat.add_le_add hinit hheap).trans_eq ?_⟩
  rw [hinspections, opCost]
  grind

private lemma adjacency_length_degree {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (G : SimpleGraph (Fin n))
    (hadj : ∀ u v : Fin n, v ∈ graph.adjacency u ↔ G.Adj u v)
    (hn : ∀ u : Fin n, (graph.adjacency u).Nodup) (u : Fin n) :
    by
      classical
      exact (graph.adjacency u).length = G.degree u := by
  classical
  have heq : (graph.adjacency u).toFinset = G.neighborFinset u := by
    ext v
    simp [hadj]
  calc
    (graph.adjacency u).length = (graph.adjacency u).toFinset.card :=
      (List.toFinset_card_of_nodup (hn u)).symm
    _ = (G.neighborFinset u).card := congrArg Finset.card heq
    _ = G.degree u := G.card_neighborFinset_eq_degree u

private lemma adjacency_sum_twice_edges {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (G : SimpleGraph (Fin n))
    (hadj : ∀ u v : Fin n, v ∈ graph.adjacency u ↔ G.Adj u v)
    (hn : ∀ u : Fin n, (graph.adjacency u).Nodup) :
    by
      classical
      exact (graph.vertices.map (fun v => (graph.adjacency v).length)).sum =
        2 * G.edgeFinset.card := by
  classical
  have hv : graph.vertices.toFinset = Finset.univ := by
    ext v
    simp [graph.vertices_complete]
  rw [← List.sum_toFinset _ graph.vertices_nodup, hv]
  calc
    ∑ v : Fin n, (graph.adjacency v).length = ∑ v : Fin n, G.degree v :=
      Finset.sum_congr rfl (fun v _ => adjacency_length_degree graph G hadj hn v)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- **Number of adjacency inspections in Prim's algorithm.** Let $W$ be a linearly ordered type
with a zero element, let $D$ be a directed adjacency structure on the vertices $0, \dots, n-1$
with adjacency lists $A(u)$, let $w$ assign a weight in $W$ to every unordered pair of vertices,
not necessarily distinct, and let $r$ be a vertex. The number of adjacency entries inspected by
Prim's algorithm on $D$, $w$ and $r$ equals the sum of the lengths $|A(u)|$ over all vertices
$u$. -/
public theorem prim_inspections {W : Type u} [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W) (root : Fin n) :
    (prim graph weight root).time.2.1 =
      (graph.vertices.map (fun v => (graph.adjacency v).length)).sum :=
  (worker_cost graph weight root 0).1

/-- **Bound on key comparisons in Prim's algorithm.** Let $W$ be a linearly ordered type with a
zero element, let $D$ be a directed adjacency structure on the vertices $0, \dots, n-1$ with
adjacency lists $A(u)$, let $w$ assign a weight in $W$ to every unordered pair of vertices, not
necessarily distinct, and let $r$ be a vertex. The number of inspected adjacency entries that
Prim's algorithm on $D$, $w$ and $r$ finds still in the queue, which is its number of key
comparisons, is at most the sum of the lengths $|A(u)|$ over all vertices $u$. -/
public theorem prim_key_tests_le {W : Type u} [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W) (root : Fin n) :
    (prim graph weight root).time.2.2 ≤
      (graph.vertices.map (fun v => (graph.adjacency v).length)).sum :=
  (worker_cost graph weight root 0).2.1

/-- **Logarithmic heap cost of Prim's algorithm.** Let $W$ be a linearly ordered type with a zero
element, let $D$ be a directed adjacency structure on the vertices $0, \dots, n-1$ with adjacency
lists $A(u)$, let $w$ assign a weight in $W$ to every unordered pair of vertices, not necessarily
distinct, let $r$ be a vertex, and let $a$ be the sum of the lengths $|A(u)|$ over all vertices
$u$. Each of the five heap event counts of Prim's algorithm on $D$, $w$ and $r$ (comparisons,
swaps, reads of the position vector, writes to the position vector, and entry appends, pops or
replacements) is at most $20(2n + a)(\lfloor \log_2(n + 1) \rfloor + 1) + a$. -/
public theorem prim_heap_time {W : Type u} [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W) (root : Fin n) :
    let a := (graph.vertices.map (fun v => (graph.adjacency v).length)).sum
    ∀ c : Fin 5, (prim graph weight root).time.1 c ≤
      20 * (2 * n + a) * (Nat.log2 (n + 1) + 1) + a :=
  fun c => (worker_cost graph weight root c).2.2

/-- **Adjacency inspections of Prim's algorithm on a simple graph.** Let $W$ be a linearly
ordered type with a zero element, let $G$ be a simple graph on the vertices $0, \dots, n-1$, let
$D$ be a directed adjacency structure on the same vertices with adjacency lists $A(u)$, let $w$
assign a weight in $W$ to every unordered pair of vertices, not necessarily distinct, and let
$r$ be a vertex. Suppose that for all vertices $u$ and $v$, $v$ occurs in $A(u)$ exactly when
$u$ and $v$ are adjacent in $G$, and that no list $A(u)$ has repeated entries. Then the number
of adjacency entries inspected by Prim's algorithm on $D$, $w$ and $r$ is twice the number of
edges of $G$. -/
public theorem prim_edge_inspections {W : Type u} [LinearOrder W] [Zero W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (G : SimpleGraph (Fin n))
    (weight : Sym2 (Fin n) → W) (root : Fin n) : by
    classical
    exact (∀ u v : Fin n, v ∈ graph.adjacency u ↔ G.Adj u v) →
      (∀ u : Fin n, (graph.adjacency u).Nodup) →
      (prim graph weight root).time.2.1 = 2 * G.edgeFinset.card := by
  classical
  intro hadj hn
  exact (prim_inspections graph weight root).trans (adjacency_sum_twice_edges graph G hadj hn)

end Cslib.Algorithms.Lean.Prim
