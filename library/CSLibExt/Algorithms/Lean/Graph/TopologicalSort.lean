/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Init.Data.Queue
public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup

import CSLibExt.Algorithms.Lean.DataStructures.Queue.Semantics
import all Init.Data.Queue
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Deterministic FIFO topological sorting

This file implements Kahn topological sorting for finite executable directed graphs. A successful
run returns a complete duplicate-free order whose edges point forward. A failed run returns the
exact remaining vertices and yields a contained simple directed cycle.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean

namespace TopologicalSort

/-- **Indegree within a vertex list.** For a finite directed graph $G$, a list $R$ of vertices and
a vertex $v$, the indegree of $v$ within $R$ is the number of entries $u$ of $R$, counted with
multiplicity, such that $G$ has an edge from $u$ to $v$. -/
public def indegreeWithin {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (remaining : List α) (v : α) : Nat :=
  remaining.countP (fun u => g.hasEdge u v)

/-- **Indegree.** Let the vertices have decidable equality. The indegree of a vertex $v$ in a finite
directed graph $G$ is the number of vertices $u$ such that $G$ has an edge from $u$ to $v$; repeated
entries in adjacency lists count once. -/
public def indegree {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (v : α) : Nat :=
  indegreeWithin g g.vertices v

private abbrev State (α : Type u) :=
  List α × (α → Nat) × Std.Queue α × List α

private abbrev State.remaining {α : Type u} (s : State α) : List α := s.1

private abbrev State.degrees {α : Type u} (s : State α) : α → Nat := s.2.1

private abbrev State.queue {α : Type u} (s : State α) : Std.Queue α := s.2.2.1

private abbrev State.output {α : Type u} (s : State α) : List α := s.2.2.2

private abbrev initialState {α : Type u} [DecidableEq α] (g : DirectedAdjacency α) : State α :=
  (g.vertices,
    indegreeWithin g g.vertices,
    Std.Queue.mk [] (g.vertices.filter fun v => indegreeWithin g g.vertices v == 0),
    [])

/-- **Outcome of Kahn's topological sort.** The result of Kahn's topological sorting algorithm on a
graph with vertices of type $\alpha$ is either a success, carrying a list of vertices, or a failure,
carrying the list of vertices processed before the queue emptied and the list of vertices that
remain. -/
public inductive Result (α : Type u) where
  /-- Every vertex was processed in this order. -/
  | success (order : List α)
  /-- The queue emptied after `processed`, leaving exactly `remaining`. -/
  | failure (processed remaining : List α)
  deriving DecidableEq, Repr

/-- **Kahn's topological sort.** Run Kahn's algorithm with a first-in first-out queue on a finite
directed graph $G$ whose vertices are enumerated as $v_1, \dots, v_n$. Initially every vertex is
remaining, the counter of each vertex is its number of in-neighbours, and the queue holds the
vertices with no in-neighbours in enumeration order. At each of $n$ steps, if the queue is nonempty,
its front vertex $x$ is removed from the queue and from the remaining vertices and appended to the
output; then each distinct out-neighbour $y$ of $x$ that is still remaining, taken in order of first
occurrence in the adjacency list of $x$, has its counter decreased by one and joins the back of the
queue if that counter was $1$. If no vertices remain after the $n$ steps, the result is a success
with the output list; otherwise it is a failure with the output list as the processed vertices and
the remaining vertices in enumeration order. -/
public def sort {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) : Result α :=
  let advance := fun (s : List α × (α → Nat) × Std.Queue α × List α) =>
    match s.2.2.1.dequeue? with
    | none => s
    | some (vertex, queue) =>
        let remaining := s.1.erase vertex
        let rec dedup (seen : α → Bool) : List α → List α
          | [] => []
          | target :: neighbors =>
              if seen target then dedup seen neighbors
              else target :: dedup (Function.update seen target true) neighbors
        let scan := dedup (fun _ => false) (g.adjacency vertex)
        let (degrees, queue) := scan.foldl (fun result v =>
              if v ∈ remaining && g.hasEdge vertex v then
                let old := result.1 v
                (Function.update result.1 v (old - 1),
                  if old == 1 then result.2.enqueue v else result.2)
              else
                result) (s.2.1, queue)
        (remaining, degrees, queue, s.2.2.2 ++ [vertex])
  let final := advance^[g.vertices.length]
    (g.vertices,
      indegreeWithin g g.vertices,
      Std.Queue.mk [] (g.vertices.filter fun v => indegreeWithin g g.vertices v == 0),
      [])
  if final.1.isEmpty then .success final.2.2.2 else .failure final.2.2.2 final.1

private theorem mem_dedup {α : Type u} [DecidableEq α]
    (seen : α → Bool) (neighbors : List α) (v : α) :
    v ∈ sort.dedup seen neighbors ↔ v ∈ neighbors ∧ seen v = false := by
  induction neighbors generalizing seen with
  | nil => simp [sort.dedup]
  | cons w neighbors ih => grind [sort.dedup, Function.update_apply]

private theorem nodup_dedup {α : Type u} [DecidableEq α]
    (seen : α → Bool) (neighbors : List α) : (sort.dedup seen neighbors).Nodup := by
  induction neighbors generalizing seen with
  | nil => simp [sort.dedup]
  | cons w neighbors ih => grind [sort.dedup, mem_dedup, Function.update_apply]

/-- The distinct entries of the adjacency list of `u`, in order of first occurrence. -/
private abbrev neighborScan {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (u : α) : List α :=
  sort.dedup (fun _ => false) (g.adjacency u)

/-- The function folded by `sort`: if `v` is in `remaining` and has an edge from `u`, lower its
counter by one (truncated at `0`) and enqueue it when that counter was `1`; otherwise change
nothing. -/
private abbrev relax {α : Type u} [DecidableEq α] (g : DirectedAdjacency α) (u : α)
    (remaining : List α) (result : (α → Nat) × Std.Queue α) (v : α) :
    (α → Nat) × Std.Queue α :=
  if v ∈ remaining && g.hasEdge u v then
    let old := result.1 v
    (Function.update result.1 v (old - 1),
      if old == 1 then result.2.enqueue v else result.2)
  else
    result

private def step {α : Type u} [DecidableEq α] (g : DirectedAdjacency α) (s : State α) :
    Option (State α) :=
  match s.queue.dequeue? with
  | none => none
  | some (u, queue) =>
      let remaining := s.remaining.erase u
      let (degrees, queue) := (neighborScan g u).foldl (relax g u remaining) (s.degrees, queue)
      some (remaining, degrees, queue, s.output ++ [u])

/-- Folding `relax` over a duplicate-free list `scan` lowers by one (truncated at `0`) the counter
of each entry of `scan` that is in `remaining` and has an edge from `u`, keeps every other counter,
and enqueues, in the order of `scan`, the entries so lowered whose counter was `1`. -/
private theorem foldl_relax {α : Type u} [DecidableEq α] (g : DirectedAdjacency α) (u : α)
    (remaining scan : List α) (hscan : scan.Nodup) (r : (α → Nat) × Std.Queue α) :
    (∀ x, (scan.foldl (relax g u remaining) r).1 x =
      if x ∈ scan ∧ x ∈ remaining ∧ g.hasEdge u x = true then r.1 x - 1 else r.1 x) ∧
    Queue.contents (scan.foldl (relax g u remaining) r).2 = Queue.contents r.2 ++
      scan.filter fun x => x ∈ remaining ∧ g.hasEdge u x = true ∧ r.1 x = 1 := by
  induction scan generalizing r with
  | nil => simp
  | cons v scan ih =>
      obtain ⟨hv, hscan⟩ := List.nodup_cons.mp hscan
      obtain ⟨h1, h2⟩ := ih hscan (relax g u remaining r v)
      clear ih
      have hr (x : α) : (relax g u remaining r v).1 x =
          if x = v ∧ v ∈ remaining ∧ g.hasEdge u v = true then r.1 x - 1 else r.1 x := by
        unfold relax
        split <;> simp_all [Function.update_apply]
      have hq : Queue.contents (relax g u remaining r v).2 = Queue.contents r.2 ++
          if v ∈ remaining ∧ g.hasEdge u v = true ∧ r.1 v = 1 then [v] else [] := by
        unfold relax
        split <;> simp_all
        split <;> simp
      rw [List.foldl_cons]
      refine ⟨fun x => ?_, ?_⟩
      · rw [h1, hr]
        clear h1 h2 hr hq
        grind
      · rw [h2, hq, List.append_assoc, List.filter_congr (q := fun x =>
          decide (x ∈ remaining ∧ g.hasEdge u x = true ∧ r.1 x = 1)) fun x hx => by grind]
        clear h1 h2 hr hq
        grind

/-- The invariant of the run on `g`: the output and the remaining vertices together list the
vertices of `g` once each; the counter of a remaining vertex is its indegree within the remaining
vertices; the queue holds, once each, exactly the remaining vertices with counter `0`; and for every
edge into an output vertex, its source comes strictly earlier in the output. -/
private structure StateInvariant {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (s : State α) : Prop where
  perm : (s.output ++ s.remaining).Perm g.vertices
  degrees : ∀ v ∈ s.remaining, s.degrees v = indegreeWithin g s.remaining v
  queue_nodup : (Queue.contents s.queue).Nodup
  mem_queue : ∀ v, v ∈ Queue.contents s.queue ↔ v ∈ s.remaining ∧ s.degrees v = 0
  ordered : ∀ u v, g.hasEdge u v = true → v ∈ s.output →
    s.output.idxOf u < s.output.idxOf v

private theorem initialState_invariant {α : Type u} [DecidableEq α] (g : DirectedAdjacency α) :
    StateInvariant g (initialState g) := by
  constructor <;> simp [Queue.contents, g.vertices_nodup.filter, State.output, State.remaining,
    State.degrees]

private theorem step_invariant {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (s s' : State α) (h : StateInvariant g s)
    (hstep : step g s = some s') :
    StateInvariant g s' ∧ s'.output.length = s.output.length + 1 := by
  unfold step at hstep
  split at hstep
  · contradiction
  rename_i u queue hq
  obtain ⟨rem, deg, _, out⟩ := s
  obtain ⟨hperm, hdeg, hqueue, hmem, hord⟩ := h
  rw [Queue.contents_eq_cons_of_dequeue?_eq_some hq] at hqueue hmem
  dsimp only [State.remaining, State.degrees, State.queue, State.output] at *
  obtain ⟨hu, hu0⟩ := (hmem u).mp (by simp)
  have hnodup := hperm.nodup_iff.mpr g.vertices_nodup
  have hrem : rem.Nodup := hnodup.of_append_right
  have hscan (x : α) : x ∈ neighborScan g u ↔ g.hasEdge u x = true := by
    simp [mem_dedup, DirectedAdjacency.hasEdge]
  have hsnodup := nodup_dedup (fun _ => false) (g.adjacency u)
  obtain ⟨h1, h2⟩ := foldl_relax g u (rem.erase u) _ hsnodup (deg, queue)
  generalize (neighborScan g u).foldl (relax g u (rem.erase u)) (deg, queue) = r at *
  cases Option.some.inj hstep
  simp only [hscan, hrem.mem_erase_iff, and_assoc] at h1 h2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩ <;>
    dsimp only [State.remaining, State.degrees, State.queue, State.output]
  · refine List.Perm.trans ?_ hperm
    simpa using (List.perm_cons_erase hu).symm.append_left out
  · intro v hv
    rw [hrem.mem_erase_iff] at hv
    have := hdeg v hv.2
    rw [h1, indegreeWithin, List.countP_erase]
    simp only [indegreeWithin] at this
    grind
  · rw [h2]
    refine List.nodup_append.mpr ⟨(List.nodup_cons.mp hqueue).2, hsnodup.filter _, ?_⟩
    grind
  · intro v
    rw [h2, h1, hrem.mem_erase_iff]
    have := hmem v
    grind
  · intro a b hab hb
    have hcover := hperm.mem_iff.mpr (g.vertices_complete a)
    have hzero (ha : a ∈ rem) : ¬g.hasEdge a u = true :=
      List.countP_eq_zero.mp ((hdeg u hu).symm.trans hu0) a ha
    have := hord a b hab
    have := List.idxOf_lt_length_iff (l := out) (a := a)
    grind

/-- Some state that satisfies the invariant and has an empty queue gives the result of `sort g`:
success with its output if it has no remaining vertex, and otherwise failure with its output and its
remaining vertices. -/
private theorem sort_spec {α : Type u} [DecidableEq α] [Hashable α] (g : DirectedAdjacency α) :
    ∃ s, StateInvariant g s ∧ Queue.contents s.queue = [] ∧
      sort g =
        if s.remaining.isEmpty then .success s.output else .failure s.output s.remaining := by
  let advance (s : State α) : State α := (step g s).getD s
  have key (k : Nat) : StateInvariant g (advance^[k] (initialState g)) ∧
      (Queue.contents (advance^[k] (initialState g)).queue = [] ∨
        (advance^[k] (initialState g)).output.length = k) := by
    induction k with
    | zero => exact ⟨initialState_invariant g, Or.inr rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        generalize advance^[k] (initialState g) = s at ih
        cases hstep : step g s with
        | none =>
            have hq : Queue.contents s.queue = [] := by
              rw [← Queue.dequeue?_eq_none_iff]
              unfold step at hstep
              split at hstep <;> simp_all
            simpa [advance, hstep] using And.intro ih.1 (Or.inl hq)
        | some s' =>
            obtain ⟨h, hlen⟩ := step_invariant g s s' ih.1 hstep
            have : Queue.contents s.queue ≠ [] := by
              rw [ne_eq, ← Queue.dequeue?_eq_none_iff]
              unfold step at hstep
              split at hstep <;> simp_all
            simpa [advance, hstep, h, hlen] using Or.inr (ih.2.resolve_left this)
  obtain ⟨h, hdone⟩ := key g.vertices.length
  refine ⟨_, h, hdone.elim id fun hlen => ?_, ?_⟩
  · have := h.perm.length_eq
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    have := List.length_pos_of_mem ((h.mem_queue v).mp hv).1
    grind
  · have hadvance : advance = fun s => match s.2.2.1.dequeue? with
        | none => s
        | some (u, queue) =>
            let r := (neighborScan g u).foldl (relax g u (s.1.erase u)) (s.2.1, queue)
            (s.1.erase u, r.1, r.2, s.2.2.2 ++ [u]) := by
      funext s
      cases hq : s.2.2.1.dequeue? <;> simp [advance, step, State.queue, hq, State.remaining,
        State.degrees, State.output]
    rw [hadvance]
    rfl

/-- **Directed cycle within a vertex list.** Let $G$ be a finite directed graph and $R$ a list of
vertices. A list $c = [c_1, \dots, c_k]$ of vertices is a directed cycle of $G$ in $R$ when
$k \ge 1$, the vertices $c_1, \dots, c_k$ are pairwise distinct, $G$ has an edge from $c_i$ to
$c_{i+1}$ for each $1 \le i < k$ and an edge from $c_k$ to $c_1$, and every $c_i$ lies in $R$. -/
public def DirectedCycleIn {α : Type u}
    (g : DirectedAdjacency α) (remaining cycle : List α) : Prop :=
  cycle ≠ [] ∧
  cycle.Nodup ∧
  cycle.IsChain g.Edge ∧
  (match cycle with
    | [] => false
    | first :: rest => g.Edge (List.getLast (first :: rest) (by simp)) first) ∧
  ∀ v ∈ cycle, v ∈ remaining

/-- **Characterization of directed cycles within a vertex list.** Let $G$ be a finite directed
graph and let $R$ and $c = [c_1, \dots, c_k]$ be lists of vertices. Then $c$ is a directed cycle
of $G$ in $R$ if and only if $k \ge 1$, the vertices $c_1, \dots, c_k$ are pairwise distinct,
$G$ has an edge from $c_i$ to $c_{i+1}$ for every $1 \le i < k$, $G$ has an edge from $c_k$ to
$c_1$, and every $c_i$ lies in $R$. -/
public theorem directedCycleIn_iff {α : Type u}
    (g : DirectedAdjacency α) (remaining cycle : List α) :
    DirectedCycleIn g remaining cycle ↔
      ∃ hne : cycle ≠ [],
        cycle.Nodup ∧
        cycle.IsChain g.Edge ∧
        g.Edge (cycle.getLast hne) (cycle.head hne) ∧
        ∀ v ∈ cycle, v ∈ remaining := by
  cases cycle <;> simp [DirectedCycleIn]

/-- If every entry of `rem` has an in-neighbour in `rem` and `v :: tail` is a duplicate-free path of
`g` inside `rem`, then `g` has a directed cycle in `rem`: extend the path backwards until an
in-neighbour repeats. -/
private theorem exists_cycle {α : Type u} (g : DirectedAdjacency α) (rem : List α)
    (hpred : ∀ v ∈ rem, ∃ u ∈ rem, g.Edge u v) (v : α) (tail : List α)
    (hnodup : (v :: tail).Nodup) (hsub : v :: tail ⊆ rem) (hchain : (v :: tail).IsChain g.Edge) :
    ∃ cycle, DirectedCycleIn g rem cycle := by
  classical
  obtain ⟨u, hu, huv⟩ := hpred v (hsub (by simp))
  by_cases hseen : u ∈ v :: tail
  · obtain ⟨a, b, hab⟩ := List.append_of_mem hseen
    have hpre : a ++ [u] <+: v :: tail := ⟨b, by simp [hab]⟩
    refine ⟨a ++ [u], (directedCycleIn_iff g rem _).mpr ⟨by simp, hnodup.sublist hpre.sublist,
      hchain.prefix hpre, ?_, fun x hx => hsub (hpre.subset hx)⟩⟩
    have hhead : (a ++ [u]).head (by simp) = v := by cases a <;> simp_all
    simpa [hhead] using huv
  · exact exists_cycle g rem hpred u (v :: tail) (by simp_all) (by simp_all)
      (List.isChain_cons_cons.mpr ⟨huv, hchain⟩)
termination_by rem.length - (v :: tail).length
decreasing_by
  have := List.Nodup.length_le_of_subset (l₁ := u :: v :: tail) (l₂ := rem) (by simp_all)
    (by simp_all)
  grind

/-- **Acyclic directed graph.** A finite directed graph $G$ is acyclic when it has no directed
cycle, that is, no nonempty list $[c_1, \dots, c_k]$ of pairwise distinct vertices such that $G$
has an edge from $c_i$ to $c_{i+1}$ for each $1 \le i < k$ and an edge from $c_k$ to $c_1$. -/
public def IsAcyclic {α : Type u} (g : DirectedAdjacency α) : Prop :=
  ¬ ∃ cycle, DirectedCycleIn g g.vertices cycle

/-- **Acyclicity means having no directed cycle.** A finite directed graph $G$ is acyclic if and
only if there is no directed cycle of $G$ in its vertex list, that is, no nonempty list of
pairwise distinct vertices in which each vertex has an edge to the next and the last vertex has
an edge to the first. -/
public theorem isAcyclic_iff_no_directedCycle {α : Type u}
    (g : DirectedAdjacency α) :
    IsAcyclic g ↔ ¬ ∃ cycle, DirectedCycleIn g g.vertices cycle := Iff.rfl

/-- **Topological order.** A list $L$ of vertices of a finite directed graph $G$ is a topological
order of $G$ when $L$ has no duplicates, a vertex lies in $L$ exactly when it lies in the vertex
enumeration of $G$, and for every edge $u \to v$ of $G$ the first position of $u$ in $L$ is strictly
smaller than the first position of $v$ in $L$. -/
public def IsTopologicalOrder {α : Type u} [DecidableEq α]
    (g : DirectedAdjacency α) (order : List α) : Prop :=
  order.Nodup ∧
  (∀ v, v ∈ order ↔ v ∈ g.vertices) ∧
  ∀ u v, g.Edge u v → order.idxOf u < order.idxOf v

/-- **A successful topological sort has no repeated vertex.** If Kahn's topological sort on a
finite directed graph $G$ returns a success with list $L$, then $L$ has no duplicates. -/
public theorem success_nodup {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (order : List α)
    (h : sort g = .success order) : order.Nodup := by
  obtain ⟨s, hs, -, he⟩ := sort_spec g
  have := hs.perm.nodup_iff.mpr g.vertices_nodup
  grind

/-- **A successful topological sort lists every vertex.** If Kahn's topological sort on a finite
directed graph $G$ returns a success with list $L$, then a vertex lies in $L$ if and only if it
lies in the vertex enumeration of $G$. -/
public theorem success_coverage {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (order : List α)
    (h : sort g = .success order) : ∀ v, v ∈ order ↔ v ∈ g.vertices := by
  obtain ⟨s, hs, -, he⟩ := sort_spec g
  have := fun v => hs.perm.mem_iff (a := v)
  grind

/-- **A successful topological sort points every edge forward.** If Kahn's topological sort on a
finite directed graph $G$ returns a success with list $L$, then for every edge $u \to v$ of $G$ the
first position of $u$ in $L$ is strictly smaller than the first position of $v$ in $L$. -/
public theorem success_edge_forward {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (order : List α) (h : sort g = .success order) :
    ∀ u v, g.Edge u v → order.idxOf u < order.idxOf v := by
  intro u v hedge
  obtain ⟨s, hs, -, he⟩ := sort_spec g
  have := hs.ordered u v ((g.hasEdge_eq_true u v).mpr hedge)
  have := (success_coverage g order h v).mpr (g.vertices_complete v)
  grind

/-- **A successful topological sort is a topological order.** If Kahn's topological sort on a
finite directed graph $G$ returns a success with list $L$, then $L$ is a topological
order of $G$. -/
public theorem success_isTopologicalOrder {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (order : List α) (h : sort g = .success order) :
    IsTopologicalOrder g order :=
  ⟨success_nodup g order h, success_coverage g order h, success_edge_forward g order h⟩

/-- **A failed Kahn run splits the vertices into processed and unprocessed ones.** Let $G$ be a
finite directed graph. If deterministic FIFO Kahn topological sorting of $G$ fails after
processing the vertex list $P$ and leaving the vertex list $R$ unprocessed, then $R$ is nonempty,
neither $P$ nor $R$ has repeated entries, a vertex lies in the vertex list of $G$ if and only if
it lies in $P$ or in $R$, and no vertex lies in both $P$ and $R$. -/
public theorem failure_remainder {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (processed remaining : List α)
    (h : sort g = .failure processed remaining) :
    remaining ≠ [] ∧ processed.Nodup ∧ remaining.Nodup ∧
      (∀ v, v ∈ g.vertices ↔ v ∈ processed ∨ v ∈ remaining) ∧
      (∀ v ∈ processed, v ∉ remaining) := by
  obtain ⟨s, hs, -, he⟩ := sort_spec g
  have hnodup := List.nodup_append.mp (hs.perm.nodup_iff.mpr g.vertices_nodup)
  have := fun v => hs.perm.mem_iff (a := v)
  grind

/-- **Unprocessed vertices of a failed Kahn run have positive indegree among the unprocessed.**
Let $G$ be a finite directed graph. If deterministic FIFO Kahn topological sorting of $G$ fails
after processing the vertex list $P$ and leaving the vertex list $R$ unprocessed, then for every
vertex $v$ in $R$ the indegree of $v$ within $R$, the number of entries $u$ of $R$ such that $G$
has an edge from $u$ to $v$, is positive. -/
public theorem failure_positive_indegree {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (processed remaining : List α)
    (h : sort g = .failure processed remaining) :
    ∀ v ∈ remaining, 0 < indegreeWithin g remaining v := by
  obtain ⟨s, hs, hq, he⟩ := sort_spec g
  intro v hv
  have := hs.mem_queue v
  have := hs.degrees v
  grind

/-- **A failed Kahn run leaves a directed cycle.** Let $G$ be a finite directed graph. If
deterministic FIFO Kahn topological sorting of $G$ fails after processing the vertex list $P$
and leaving the vertex list $R$ unprocessed, then $G$ has a directed cycle in $R$: a nonempty
list of pairwise distinct vertices of $R$ in which each vertex has an edge to the next and the
last vertex has an edge to the first. -/
public theorem failure_cycle {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (processed remaining : List α)
    (h : sort g = .failure processed remaining) :
    ∃ cycle, DirectedCycleIn g remaining cycle := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (failure_remainder g processed remaining h).1
  refine exists_cycle g remaining (fun v hv => ?_) v [] (by simp) (by simpa) (by simp)
  obtain ⟨u, hu, huv⟩ := List.countP_pos_iff.mp
    (failure_positive_indegree g processed remaining h v hv)
  exact ⟨u, hu, (g.hasEdge_eq_true _ _).mp huv⟩

/-- **Success of Kahn's algorithm implies acyclicity.** If Kahn's topological sort on a finite
directed graph $G$ returns a success, then $G$ is acyclic. -/
public theorem success_implies_acyclic {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (order : List α) (h : sort g = .success order) : IsAcyclic g := by
  rintro ⟨cycle, hc⟩
  obtain ⟨hne, -, hchain, hclose, -⟩ := (directedCycleIn_iff g g.vertices cycle).1 hc
  have hforward := success_edge_forward g order h
  have hlast := hforward _ _ hclose
  obtain _ | ⟨x, _ | ⟨y, ys⟩⟩ := cycle
  · contradiction
  · simp at hlast
  · have hle := (hchain.imp hforward).rel_cons (List.getLast_mem (List.cons_ne_nil y ys))
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y ys)] at hlast
    omega

/-- **Kahn's algorithm succeeds on acyclic graphs.** If a finite directed graph $G$, given by a
vertex enumeration and adjacency lists, is acyclic, then deterministic FIFO Kahn topological
sorting of $G$ returns success with some vertex order. -/
public theorem acyclic_implies_success {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) (hacyclic : IsAcyclic g) :
    ∃ order, sort g = .success order := by
  cases hsort : sort g with
  | success order => exact ⟨order, rfl⟩
  | failure processed remaining =>
      obtain ⟨cycle, hne, hnodup, hchain, hclose, hmem⟩ :=
        failure_cycle g processed remaining hsort
      exact (hacyclic ⟨cycle, hne, hnodup, hchain, hclose,
        fun v _ => g.vertices_complete v⟩).elim

/-- **Kahn's algorithm succeeds exactly on acyclic graphs.** For every finite directed graph $G$,
Kahn's topological sort on $G$ returns a success if and only if $G$ is acyclic. -/
public theorem succeeds_iff_acyclic {α : Type u} [DecidableEq α] [Hashable α]
    (g : DirectedAdjacency α) :
    (∃ order, sort g = .success order) ↔ IsAcyclic g :=
  ⟨fun ⟨order, h⟩ => success_implies_acyclic g order h, acyclic_implies_success g⟩

end TopologicalSort

end Cslib.Algorithms.Lean
