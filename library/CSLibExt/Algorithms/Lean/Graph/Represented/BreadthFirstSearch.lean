/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Graph_Algorithms/Vwalk.thy` (Archive of Formal Proofs, entry
`Elementary Graph Traversal Algorithms`, https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)

`thys/Graph_Algorithms/Dist.thy` (Archive of Formal Proofs, entry
`Elementary Graph Traversal Algorithms`, https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)

`thys/Graph_Algorithms/BFS_2.thy` (Archive of Formal Proofs, entry
`Elementary Graph Traversal Algorithms`, https://www.isa-afp.org/entries/Graph_Algorithms.html):
Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
Copyright (c) 2004, contributing authors (see author notice in individual files)
All rights reserved.
Licensed under the BSD License of the Archive of Formal Proofs (https://isa-afp.org/LICENSE).
Authors: Mohammad Abdulaziz (the entry metadata dates the entry 2025-01-14)
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Represented.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Distances and breadth-first search on a represented graph

Extended-natural distances in an abstract graph, then multi-source
breadth-first search over an adjacency-map graph, building a DAG of
parents rather than a tree.  `BFSData` fixes the graph ADT, binary set
operations, the graph, a set of sources, and the two frontier operations
with their specifications; `BFSContext` adds the hypotheses on the graph
and the sources.  The sources have to be vertices of the abstract graph,
but there needn't be any: the empty source set forms a context, and every
distance from it is `⊤`.  This module imports only the represented-graph
basics, so the walk lemmas the distance proofs need are proved locally
and stay private.

## Distances

`distance` is an infimum over the subtype of walks, so it's `⊤` when
that subtype is empty and otherwise the least walk edge count, with a
walk attaining it.  The section proves the triangle inequality, that
more edges and more sources can't increase a distance, how shortest
walks split, and the properties of distance from a set of sources that
the search below reads off.

## The total run, and what is proved

Isabelle defines this search by partial recursion and proves termination
afterwards, through a domain predicate and a lexicographic relation.
This module doesn't reproduce either layer.  `bfsFuel` recurses on
explicit fuel while the represented frontier differs from the represented
empty set, and `bfs` supplies fuel sized from `bfsMeasure` — the
undiscovered vertices of the graph, plus one when there's a frontier to
process — plus one more.  Well-formedness and the subset invariant are
enough to show that this fuel finishes (`bfs_current_empty`), that a
call step drops the measure (`bfsMeasure_step_lt`), and hence to give
computation induction (`bfsInduct_of_well_formed_subsets`) and the
recursive equation for `bfs`.  Fuel stability
(`bfs_eq_bfsFuel_of_current_empty`) identifies `bfs` with any fueled run
that reaches an empty frontier, which is what an executable run with a
computable fuel bound needs.  Away from that proved class, `bfs` still
runs its measure-sized steps and may truncate.

All eleven invariants have one-step preservation proofs for an arbitrary
state, and each one has individual whole-run theorems for any amount of
fuel and for `bfs`.  The five invariants that the cited formalization
carries only inside larger hypotheses are named separately here, under
the smaller bundles their preservation closes over.  For the run from
the initial state the module also proves a level characterization of the
`k`-th iterate (`iterate_initialState`): the frontier is distance level
`k`, the visited set is the levels below it, and the DAG holds exactly
the graph edges whose source has finite source distance, whose
destination is one farther away, and whose destination distance is at
most `k`.  The finiteness and the bound aren't decoration: an edge
between unreachable vertices satisfies `⊤ = ⊤ + 1`, but it isn't a
parent edge at any iterate.  Correctness reads off that description —
an unvisited vertex is unreachable from every source
(`bfs_correct_unvisited`), a visited non-source keeps its graph distance in the final DAG
(`bfs_correct_distance`), and every DAG walk from a source is shortest
(`bfs_correct_shortest`).  The three `BFS_correct_*_ret_1` lemmas keep
the other route as well, with correctness at an arbitrary return state
separate from the runs that reach one.

## References

* [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`, `vwalk_bet_dist`,
  `triangle_ineq` and `distance_on_vwalk`; theory `BFS_2`, locale `BFS`, function `BFS`,
  `BFS_correct_1_ret_1`, `BFS_correct_2_ret_1`, `BFS_correct_3_ret_1`, `BFS_correct_1`,
  `BFS_correct_2` and `BFS_correct_3`; theory `Vwalk`, `split_vwalk` and
  `reachable_vwalk_bet_iff`)][abdulaziz2025graphtraversalafp]. Names follow the terminology of
  the cited formalization where that aids traceability, and adapted declarations name their own
  Isabelle declaration.

The two one-step theorems without individual docstrings correspond to
`invar_well_formed_holds_upd1` and `invar_subsets_holds_upd1` in theory `BFS_2`, without the
call condition their proofs don't need; each top-level `_bfs` companion follows from the fueled
theorem above it. The short distance corollaries and iterate invariant companions without
docstrings likewise follow the documented results around them. Explicit fuel, the measure, fuel
stability, the individual whole-run forms the source doesn't state, and the distance-level
characterization of the iterates are derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RepresentedGraph

section Distance

variable {V : Type*} {G H : DGraph V} {u v w x : V} {p q : List V}

/-! ### Small extended-natural facts -/

private theorem enat_le_of_lt_add_one {a b : ℕ∞} (h : a < b + 1) : a ≤ b := by
  cases b with
  | top => simp
  | coe b => exact (ENat.lt_add_one_iff (by simp)).1 h

private theorem enat_ne_top_of_le_nat {a : ℕ∞} {n : ℕ} (h : a ≤ n) : a ≠ ⊤ := by
  rintro rfl
  simp at h

/-! ### The walk facts the distance proofs need

These are the local counterparts of the `Vwalk.thy` lemmas used by
`Dist.thy` (walk splitting, concatenation, and vertices of a walk). -/

private theorem dVs_left_of_edge (h : (u, v) ∈ G) : u ∈ dVs G :=
  ⟨v, Or.inl h⟩

private theorem dVs_right_of_edge (h : (u, v) ∈ G) : v ∈ dVs G :=
  ⟨u, Or.inr h⟩

private theorem dVs_mono (h : G ⊆ H) : dVs G ⊆ dVs H := by
  rintro a ⟨b, hb | hb⟩ <;> exact ⟨b, by tauto⟩

private theorem vwalk_cons_cons_iff {vs : List V} :
    VWalk G (u :: v :: vs) ↔ (u, v) ∈ G ∧ VWalk G (v :: vs) := by
  constructor
  · intro h
    cases h with
    | cons h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact VWalk.cons h₁ h₂

private theorem dVs_of_mem_of_vwalk (h : VWalk G p) (hx : x ∈ p) : x ∈ dVs G := by
  induction h with
  | nil => simp at hx
  | single hv =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx ▸ hv
  | cons hedge _ ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact dVs_left_of_edge hedge
      · exact ih (List.mem_cons.2 hx)

private theorem vwalk_mono (h : G ⊆ H) (hp : VWalk G p) : VWalk H p := by
  induction hp with
  | nil => exact VWalk.nil
  | single hv => exact VWalk.single (dVs_mono h hv)
  | cons hedge _ ih => exact VWalk.cons (h hedge) ih

private theorem vwalkBet_mono (h : G ⊆ H) (hp : VWalkBet G u p v) :
    VWalkBet H u p v :=
  ⟨vwalk_mono h hp.1, hp.2.1, hp.2.2⟩

/-- Splitting a walk at a displayed vertex (`split_vwalk`, `vwalk_bet_pref`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`, `split_vwalk`
and `vwalk_bet_pref`)][abdulaziz2025graphtraversalafp]. -/
private theorem vwalk_append_split {p₁ p₂ : List V} (h : VWalk G (p₁ ++ x :: p₂)) :
    VWalk G (p₁ ++ [x]) ∧ VWalk G (x :: p₂) := by
  induction p₁ with
  | nil =>
      simp only [List.nil_append] at h ⊢
      exact ⟨VWalk.single (dVs_of_mem_of_vwalk h (by simp)), h⟩
  | cons a p₁ ih =>
      cases p₁ with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h ⊢
          rw [vwalk_cons_cons_iff] at h
          exact ⟨VWalk.cons h.1 (VWalk.single (dVs_right_of_edge h.1)), h.2⟩
      | cons b p₁ =>
          simp only [List.cons_append] at h ⊢
          rw [vwalk_cons_cons_iff] at h
          obtain ⟨hpre, hsuf⟩ := ih h.2
          exact ⟨VWalk.cons h.1 hpre, hsuf⟩

/-- Joining two walks that share the displayed middle vertex
(`vwalk_bet_transitive`, at the level of raw walks).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`vwalk_bet_transitive`)][abdulaziz2025graphtraversalafp]. -/
private theorem vwalk_append {p₁ p₂ : List V} (h₁ : VWalk G (p₁ ++ [x]))
    (h₂ : VWalk G (x :: p₂)) : VWalk G (p₁ ++ x :: p₂) := by
  induction p₁ with
  | nil => simpa using h₂
  | cons a p₁ ih =>
      cases p₁ with
      | nil =>
          simp only [List.cons_append, List.nil_append] at h₁ ⊢
          exact VWalk.cons (vwalk_cons_cons_iff.1 h₁).1 h₂
      | cons b p₁ =>
          simp only [List.cons_append] at h₁ ⊢
          rw [vwalk_cons_cons_iff] at h₁
          exact VWalk.cons h₁.1 (ih h₁.2)

private theorem getLast?_append_cons (p₁ p₂ : List V) (x : V) :
    (p₁ ++ x :: p₂).getLast? = (x :: p₂).getLast? := by
  rw [List.getLast?_append]
  cases h : (x :: p₂).getLast? with
  | none => simp [List.getLast?_eq_none_iff] at h
  | some y => simp

private theorem vwalkBet_prefix {p₁ p₂ : List V}
    (h : VWalkBet G u (p₁ ++ x :: p₂) v) : VWalkBet G u (p₁ ++ [x]) x := by
  refine ⟨(vwalk_append_split h.1).1, by simp, ?_, by simp⟩
  have : (p₁ ++ [x]).head? = (p₁ ++ x :: p₂).head? := by cases p₁ <;> simp
  rw [this]
  exact h.2.2.1

private theorem vwalkBet_suffix {p₁ p₂ : List V}
    (h : VWalkBet G u (p₁ ++ x :: p₂) v) : VWalkBet G x (x :: p₂) v := by
  refine ⟨(vwalk_append_split h.1).2, by simp, rfl, ?_⟩
  rw [← getLast?_append_cons]
  exact h.2.2.2

private theorem exists_cons_of_vwalkBet (h : VWalkBet G u p v) :
    ∃ p', p = u :: p' := by
  cases p with
  | nil => exact absurd rfl h.2.1
  | cons a p' =>
      have hhead := h.2.2.1
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨p', by rw [hhead]⟩

private theorem exists_append_singleton_of_vwalkBet (h : VWalkBet G u p v) :
    ∃ p₁, p = p₁ ++ [v] := by
  have hp : p ≠ [] := h.2.1
  refine ⟨p.dropLast, ?_⟩
  have h₂ := List.dropLast_append_getLast hp
  have hlast := h.2.2.2
  rw [List.getLast?_eq_some_getLast hp] at hlast
  simp only [Option.some.injEq] at hlast
  rw [hlast] at h₂
  exact h₂.symm

private theorem vwalkBet_cons (h : (u, w) ∈ G) (hp : VWalkBet G w p v) :
    VWalkBet G u (u :: p) v := by
  obtain ⟨p', rfl⟩ := exists_cons_of_vwalkBet hp
  refine ⟨VWalk.cons h hp.1, by simp, rfl, ?_⟩
  have : (u :: w :: p').getLast? = (w :: p').getLast? := by cases p' <;> simp
  rw [this]
  exact hp.2.2.2

private theorem vwalkBet_single (h : v ∈ dVs G) : VWalkBet G v [v] v :=
  ⟨VWalk.single h, by simp, rfl, rfl⟩

private theorem vwalkBet_edge (h : (u, v) ∈ G) : VWalkBet G u [u, v] v :=
  ⟨VWalk.cons h (VWalk.single (dVs_right_of_edge h)), by simp, rfl, rfl⟩

/-- Concatenating walks, with the edge count of the result. -/
private theorem vwalkBet_trans (hp : VWalkBet G u p v) (hq : VWalkBet G v q w) :
    ∃ r, VWalkBet G u r w ∧ r.length - 1 = (p.length - 1) + (q.length - 1) := by
  obtain ⟨p₁, rfl⟩ := exists_append_singleton_of_vwalkBet hp
  obtain ⟨q₂, rfl⟩ := exists_cons_of_vwalkBet hq
  refine ⟨p₁ ++ v :: q₂, ⟨vwalk_append hp.1 hq.1, by simp, ?_, ?_⟩, by simp⟩
  · have : (p₁ ++ v :: q₂).head? = (p₁ ++ [v]).head? := by cases p₁ <;> simp
    rw [this]
    exact hp.2.2.1
  · rw [getLast?_append_cons]
    exact hq.2.2.2

/-- A walk is reachability, and conversely (`reachable_vwalk_bet_iff`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Vwalk`,
`reachable_vwalk_bet_iff`)][abdulaziz2025graphtraversalafp]. -/
private theorem reachable_iff_exists_vwalkBet :
    reachable G u v ↔ ∃ p, VWalkBet G u p v := by
  constructor
  · rintro ⟨hu, hrtg⟩
    induction hrtg using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[v], vwalkBet_single hu⟩
    | head hedge _ ih =>
        obtain ⟨p, hp⟩ := ih (dVs_right_of_edge hedge)
        exact ⟨_ :: p, vwalkBet_cons hedge hp⟩
  · rintro ⟨p, hp⟩
    refine ⟨dVs_of_mem_of_vwalk hp.1 (List.mem_of_head? hp.2.2.1), ?_⟩
    have key : ∀ {p : List V} {a b : V}, VWalk G p → p.head? = some a →
        p.getLast? = some b → Relation.ReflTransGen (fun a b => (a, b) ∈ G) a b := by
      intro p a b h
      induction h generalizing a b with
      | nil => simp
      | single _ =>
          simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton]
          rintro rfl rfl
          exact Relation.ReflTransGen.refl
      | @cons x y vs hedge _ ih =>
          intro hhead hlast
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          refine Relation.ReflTransGen.head hedge (ih rfl ?_)
          have : (x :: y :: vs).getLast? = (y :: vs).getLast? := by
            cases vs <;> simp
          rwa [this] at hlast
    exact key hp.1 hp.2.2.1 hp.2.2.2

/-! ### Distance from one vertex -/

/-- The distance does not exceed the edge count of any walk
(Isabelle `vwalk_bet_dist`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`vwalk_bet_dist`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_le_length (h : VWalkBet G u p v) :
    distance G u v ≤ ((p.length - 1 : ℕ) : ℕ∞) := by
  unfold distance
  exact iInf_le (fun p : {p // VWalkBet G u p v} => ((p.1.length - 1 : ℕ) : ℕ∞)) ⟨p, h⟩

/-- The distance is infinite exactly when no walk exists
(`unreachable_dist`, `dist_reachable`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`unreachable_dist` and `dist_reachable`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_eq_top_iff :
    distance G u v = ⊤ ↔ ¬ ∃ p, VWalkBet G u p v := by
  constructor
  · intro h ⟨p, hp⟩
    have := distance_le_length hp
    rw [h] at this
    simp at this
  · intro h
    have : IsEmpty {p // VWalkBet G u p v} := ⟨fun p => h ⟨p.1, p.2⟩⟩
    simp [distance]

theorem distance_ne_top_iff :
    distance G u v ≠ ⊤ ↔ ∃ p, VWalkBet G u p v := by
  rw [Ne, distance_eq_top_iff, not_not]

/-- Finiteness of the distance is reachability (`reachable_dist`,
`dist_reachable`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`, `reachable_dist`
and `dist_reachable`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_ne_top_iff_reachable :
    distance G u v ≠ ⊤ ↔ reachable G u v := by
  rw [distance_ne_top_iff, reachable_iff_exists_vwalkBet]

theorem distance_lt_top_iff_reachable :
    distance G u v < ⊤ ↔ reachable G u v := by
  rw [lt_top_iff_ne_top]
  exact distance_ne_top_iff_reachable

theorem distance_eq_top_of_not_reachable (h : ¬ reachable G u v) :
    distance G u v = ⊤ := by
  by_contra hne
  exact h (distance_ne_top_iff_reachable.1 hne)

theorem distance_eq_top_of_not_mem_dVs_right (h : v ∉ dVs G) :
    distance G u v = ⊤ := by
  rw [distance_eq_top_iff]
  rintro ⟨p, hp⟩
  exact h (dVs_of_mem_of_vwalk hp.1 (List.mem_of_getLast? hp.2.2.2))

theorem distance_eq_top_of_not_mem_dVs_left (h : u ∉ dVs G) :
    distance G u v = ⊤ := by
  rw [distance_eq_top_iff]
  rintro ⟨p, hp⟩
  exact h (dVs_of_mem_of_vwalk hp.1 (List.mem_of_head? hp.2.2.1))

/-- A finite distance is attained by a shortest walk
(`reachable_dist_2`, `shortest_path_exists_2`).  This is where
`ENat.exists_eq_iInf` does the work: a nonempty infimum of extended naturals
is a minimum.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`reachable_dist_2` and `shortest_path_exists_2`)][abdulaziz2025graphtraversalafp]. -/
theorem exists_shortestPath_of_ne_top (h : distance G u v ≠ ⊤) :
    ∃ p, shortestPath G u p v := by
  obtain ⟨p₀, hp₀⟩ := distance_ne_top_iff.1 h
  have : Nonempty {p // VWalkBet G u p v} := ⟨⟨p₀, hp₀⟩⟩
  obtain ⟨⟨p, hp⟩, hlen⟩ :=
    ENat.exists_eq_iInf (fun p : {p // VWalkBet G u p v} => ((p.1.length - 1 : ℕ) : ℕ∞))
  exact ⟨p, hlen.symm, hp⟩

theorem exists_shortestPath_of_reachable (h : reachable G u v) :
    ∃ p, shortestPath G u p v :=
  exists_shortestPath_of_ne_top (distance_ne_top_iff_reachable.2 h)

/-- The triangle inequality for distance (`triangle_ineq`),
with no finiteness or reachability hypotheses.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`triangle_ineq`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_triangle :
    distance G u w ≤ distance G u v + distance G v w := by
  by_cases h₁ : distance G u v = ⊤
  · simp [h₁]
  by_cases h₂ : distance G v w = ⊤
  · simp [h₂]
  obtain ⟨p, hpdist, hp⟩ := exists_shortestPath_of_ne_top h₁
  obtain ⟨q, hqdist, hq⟩ := exists_shortestPath_of_ne_top h₂
  obtain ⟨r, hr, hrlen⟩ := vwalkBet_trans hp hq
  calc distance G u w ≤ ((r.length - 1 : ℕ) : ℕ∞) := distance_le_length hr
    _ = distance G u v + distance G v w := by
          rw [hrlen, hpdist, hqdist]
          norm_cast

/-- More edges can't increase a distance (`distance_subset`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_subset`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_mono (h : G ⊆ H) : distance H u v ≤ distance G u v := by
  by_cases htop : distance G u v = ⊤
  · simp [htop]
  obtain ⟨p, hpdist, hp⟩ := exists_shortestPath_of_ne_top htop
  rw [hpdist]
  exact distance_le_length (vwalkBet_mono h hp)

/-- Splitting a finite distance through `w` gives a vertex reachable from
`u`, reaching `v`, and realizing both summands (`distance_split`).  The
Isabelle statement's last conjunct is the reflexive
`distance G w' v = distance G w' v`; the statement here strengthens that
conjunct to `distance G w' v = distance G w v`, with `w` itself as the
witness, so it contains the source statement.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_split`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_split (hfin : distance G u v ≠ ⊤)
    (h : distance G u v = distance G u w + distance G w v) :
    ∃ w', reachable G u w' ∧ distance G u w' = distance G u w ∧
      reachable G w' v ∧ distance G w' v = distance G w v := by
  have h₁ : distance G u w ≠ ⊤ := fun hw => hfin (by rw [h, hw]; simp)
  have h₂ : distance G w v ≠ ⊤ := fun hw => hfin (by rw [h, hw]; simp)
  exact ⟨w, distance_ne_top_iff_reachable.1 h₁, rfl,
    distance_ne_top_iff_reachable.1 h₂, rfl⟩

/-- Mapping every walk of one graph to a walk of another, with the same
endpoints, can only decrease the distance (Isabelle `dist_eq`, whose
conclusion is this inequality rather than an equality).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_eq`)][abdulaziz2025graphtraversalafp]. -/
theorem dist_eq {f : V → V}
    (h : ∀ p, VWalkBet H u p v → VWalkBet G u (p.map f) v) :
    distance G u v ≤ distance H u v := by
  by_cases htop : distance H u v = ⊤
  · simp [htop]
  obtain ⟨p, hpdist, hp⟩ := exists_shortestPath_of_ne_top htop
  rw [hpdist]
  have := distance_le_length (h p hp)
  simpa using this

/-- The shortest-walk version of `dist_eq` (Isabelle `diet_eq'`, with the
source's spelling kept): mapping shortest walks to shortest walks can only
decrease the distance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`diet_eq'`)][abdulaziz2025graphtraversalafp]. -/
theorem diet_eq' {f : V → V}
    (h : ∀ p, shortestPath H u p v → shortestPath G u (p.map f) v) :
    distance G u v ≤ distance H u v := by
  by_cases htop : distance H u v = ⊤
  · simp [htop]
  obtain ⟨p, hp⟩ := exists_shortestPath_of_ne_top htop
  have hmap := h p hp
  rw [hp.1, hmap.1]
  simp

theorem distance_le_one_of_edge (h : (u, v) ∈ G) : distance G u v ≤ 1 := by
  have := distance_le_length (vwalkBet_edge h)
  simpa using this

/-- Crossing one edge raises the distance from any fixed vertex by at most
one (`distance_neighbourhood'`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_neighbourhood'`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_edge_le (h : (u, v) ∈ G) :
    distance G x v ≤ distance G x u + 1 :=
  le_trans distance_triangle (by gcongr; exact distance_le_one_of_edge h)

/-- The prefix of a shortest walk, up to a displayed vertex, is shortest
(`shortest_path_split_2`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_split_2`)][abdulaziz2025graphtraversalafp]. -/
theorem shortestPath_prefix {p₁ p₂ : List V}
    (h : shortestPath G u (p₁ ++ x :: p₂) v) :
    shortestPath G u (p₁ ++ [x]) x := by
  have hpre := vwalkBet_prefix h.2
  have hsuf := vwalkBet_suffix h.2
  refine ⟨le_antisymm (distance_le_length hpre) ?_, hpre⟩
  have htri := distance_triangle (G := G) (u := u) (v := x) (w := v)
  have hsufle : distance G x v ≤ (p₂.length : ℕ∞) := by
    have := distance_le_length hsuf
    simpa using this
  have hdist : distance G u v = (p₁.length : ℕ∞) + p₂.length := by
    rw [h.1]
    simp
  have hle : (p₁.length : ℕ∞) + p₂.length ≤ distance G u x + p₂.length :=
    hdist ▸ le_trans htri (by gcongr)
  have := (ENat.add_le_add_iff_right (by simp)).1 hle
  simpa using this

/-- The suffix of a shortest walk, from a displayed vertex, is shortest
(`shortest_path_split_1`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_split_1`)][abdulaziz2025graphtraversalafp]. -/
theorem shortestPath_suffix {p₁ p₂ : List V}
    (h : shortestPath G u (p₁ ++ x :: p₂) v) :
    shortestPath G x (x :: p₂) v := by
  have hpre := vwalkBet_prefix h.2
  have hsuf := vwalkBet_suffix h.2
  refine ⟨le_antisymm (distance_le_length hsuf) ?_, hsuf⟩
  have htri := distance_triangle (G := G) (u := u) (v := x) (w := v)
  have hprele : distance G u x ≤ (p₁.length : ℕ∞) := by
    have := distance_le_length hpre
    simpa using this
  have hdist : distance G u v = (p₁.length : ℕ∞) + p₂.length := by
    rw [h.1]
    simp
  have hle : (p₁.length : ℕ∞) + p₂.length ≤ p₁.length + distance G x v :=
    hdist ▸ le_trans htri (by gcongr)
  have := (ENat.add_le_add_iff_left (by simp)).1 hle
  simpa using this

/-- A vertex displayed in a shortest walk is no farther from the start
than the endpoint is (`shortest_path_split_distance`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_split_distance`)][abdulaziz2025graphtraversalafp]. -/
theorem shortest_path_split_distance {p₁ p₂ : List V}
    (h : shortestPath G u (p₁ ++ x :: p₂) v) :
    distance G u x ≤ distance G u v := by
  have hpre : distance G u x = (p₁.length : ℕ∞) := by
    have := (shortestPath_prefix h).1
    simpa using this
  have hdist : distance G u v = (p₁.length : ℕ∞) + p₂.length := by
    rw [h.1]
    simp
  rw [hpre, hdist]
  simp

/-- The membership form of `shortest_path_split_distance`
(Isabelle `shortest_path_split_distance'`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_split_distance'`)][abdulaziz2025graphtraversalafp]. -/
theorem shortest_path_split_distance' (hx : x ∈ p)
    (h : shortestPath G u p v) : distance G u x ≤ distance G u v := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
  exact shortest_path_split_distance h

private theorem exists_append_cons_append_cons_of_duplicate {x : V} {p : List V}
    (h : List.Duplicate x p) :
    ∃ p₁ p₂ p₃, p = p₁ ++ x :: (p₂ ++ x :: p₃) := by
  induction h with
  | cons_mem hmem =>
      obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem hmem
      exact ⟨[], p₂, p₃, rfl⟩
  | cons_duplicate _ ih =>
      obtain ⟨p₁, p₂, p₃, rfl⟩ := ih
      exact ⟨_ :: p₁, p₂, p₃, rfl⟩

/-- A shortest walk never repeats a vertex (`shortest_path_distinct`).
Cutting out the loop between two occurrences of the same vertex would
otherwise give a strictly shorter walk with the same endpoints.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_distinct`)][abdulaziz2025graphtraversalafp]. -/
theorem shortest_path_distinct (h : shortestPath G u p v) : p.Nodup := by
  by_contra hd
  obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.2 hd
  obtain ⟨p₁, p₂, p₃, rfl⟩ := exists_append_cons_append_cons_of_duplicate hx
  have hpre := vwalkBet_prefix (p₂ := p₂ ++ x :: p₃) h.2
  have hsuf : VWalkBet G x (x :: p₃) v := by
    have h₂ := h.2
    rw [show p₁ ++ x :: (p₂ ++ x :: p₃) = (p₁ ++ x :: p₂) ++ x :: p₃ by
      simp [List.append_assoc]] at h₂
    exact vwalkBet_suffix h₂
  obtain ⟨r, hr, hrlen⟩ := vwalkBet_trans hpre hsuf
  have hle := distance_le_length hr
  rw [h.1, hrlen] at hle
  simp only [List.length_append, List.length_cons, List.length_nil] at hle
  norm_cast at hle
  omega

/-- Distance zero means the same vertex, present in the graph
(`distance_0`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_0`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_eq_zero_iff :
    distance G u v = 0 ↔ u = v ∧ v ∈ dVs G := by
  constructor
  · intro h
    obtain ⟨p, hpdist, hp⟩ := exists_shortestPath_of_ne_top (G := G) (u := u) (v := v) (by simp [h])
    rw [h] at hpdist
    have hlen : p.length = 1 := by
      have : p.length - 1 = 0 := by exact_mod_cast hpdist.symm
      cases p with
      | nil => exact absurd rfl hp.2.1
      | cons a p' => simp at this ⊢; omega
    obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hp.2.1
    cases p' with
    | cons b p' => simp at hlen
    | nil =>
        have hhead := hp.2.2.1
        have hlast := hp.2.2.2
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton]
          at hhead hlast
        exact ⟨hhead.symm.trans hlast, by
          have := dVs_of_mem_of_vwalk hp.1 (p := [a]) (x := a) (by simp)
          rwa [hlast] at this⟩
  · rintro ⟨rfl, hv⟩
    exact le_antisymm (by simpa using distance_le_length (vwalkBet_single hv)) zero_le

/-- A vertex at finite, nonzero distance has a predecessor one step closer
(`distance_parent`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_parent`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_parent (h : distance G u v ≠ ⊤) (hne : u ≠ v) :
    ∃ w, distance G u w + 1 = distance G u v ∧ (w, v) ∈ G := by
  obtain ⟨p, hp⟩ := exists_shortestPath_of_ne_top h
  obtain ⟨p₁, rfl⟩ := exists_append_singleton_of_vwalkBet hp.2
  cases p₁ with
  | nil =>
      have hhead := hp.2.2.2.1
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      exact absurd hhead.symm hne
  | cons a p₁ =>
      -- Peel the last vertex of `a :: p₁` off as the predecessor.
      have hne₁ : a :: p₁ ≠ [] := by simp
      obtain ⟨p₂, w, hw⟩ : ∃ p₂ w, a :: p₁ = p₂ ++ [w] := by
        refine ⟨(a :: p₁).dropLast, (a :: p₁).getLast hne₁, ?_⟩
        exact (List.dropLast_append_getLast hne₁).symm
      have hshape : (a :: p₁) ++ [v] = p₂ ++ w :: [v] := by
        rw [hw]; simp
      rw [hshape] at hp
      refine ⟨w, ?_, ?_⟩
      · have hpre : distance G u w = (p₂.length : ℕ∞) := by
          have := (shortestPath_prefix hp).1
          simpa using this
        rw [hp.1, hpre]
        simp
      · have hsuf := (vwalkBet_suffix hp.2).1
        exact (vwalk_cons_cons_iff.1 hsuf).1

/-! ### Distance from a set of vertices -/

variable {U W : Set V}

/-- Every member of the source set bounds the set distance
(Isabelle `dist_set_mem`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_set_mem`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_le_distance (hu : u ∈ U) :
    distanceSet G U v ≤ distance G u v :=
  iInf₂_le u hu

/-- To bound a set distance from below, bound every member. -/
theorem le_distanceSet {a : ℕ∞} (h : ∀ u ∈ U, a ≤ distance G u v) :
    a ≤ distanceSet G U v :=
  le_iInf₂ h

@[simp] theorem distanceSet_empty : distanceSet G (∅ : Set V) v = ⊤ := by
  simp [distanceSet]

/-- The set distance is infinite exactly when every source is at infinite
distance; the empty source set is the vacuous case. -/
theorem distanceSet_eq_top_iff :
    distanceSet G U v = ⊤ ↔ ∀ u ∈ U, distance G u v = ⊤ := by
  constructor
  · intro h u hu
    exact top_le_iff.1 (h ▸ distanceSet_le_distance hu)
  · intro h
    exact le_antisymm le_top (le_distanceSet fun u hu => (h u hu).ge)

theorem distanceSet_eq_top_iff_forall_not_reachable :
    distanceSet G U v = ⊤ ↔ ∀ u ∈ U, ¬ reachable G u v := by
  rw [distanceSet_eq_top_iff]
  exact forall₂_congr fun u _ => by
    rw [← distance_ne_top_iff_reachable]
    tauto

theorem distanceSet_eq_top_of_not_mem_dVs (h : v ∉ dVs G) :
    distanceSet G U v = ⊤ :=
  distanceSet_eq_top_iff.2 fun _ _ => distance_eq_top_of_not_mem_dVs_right h

/-- A nonempty source set has an attaining source, even at infinity
(`distance_set_wit`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_wit`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_attained_of_nonempty (hU : U.Nonempty) :
    ∃ u ∈ U, distance G u v = distanceSet G U v := by
  have := hU.to_subtype
  obtain ⟨⟨u, hu⟩, h⟩ := ENat.exists_eq_iInf (fun u : U => distance G u v)
  refine ⟨u, hu, ?_⟩
  rw [h]
  simp [distanceSet, iInf_subtype]

/-- A finite set distance is attained by a source (`dist_set_not_inf`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_set_not_inf`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_attained (h : distanceSet G U v ≠ ⊤) :
    ∃ u ∈ U, distance G u v = distanceSet G U v := by
  apply distanceSet_attained_of_nonempty
  by_contra hU
  rw [Set.not_nonempty_iff_eq_empty] at hU
  exact h (by simp [hU])

theorem distanceSet_ne_top_iff :
    distanceSet G U v ≠ ⊤ ↔ ∃ u ∈ U, reachable G u v := by
  constructor
  · intro h
    obtain ⟨u, hu, hatt⟩ := distanceSet_attained h
    exact ⟨u, hu, distance_ne_top_iff_reachable.1 (hatt ▸ h)⟩
  · rintro ⟨u, hu, hr⟩ htop
    rw [distanceSet_eq_top_iff] at htop
    exact distance_ne_top_iff_reachable.2 hr (htop u hu)

/-- More edges can't increase the distance from a set of sources
(`distance_set_subset`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_subset`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_mono_graph (h : G ⊆ H) :
    distanceSet H U v ≤ distanceSet G U v := by
  apply le_distanceSet
  intro u hu
  exact le_trans (distanceSet_le_distance hu) (distance_mono h)

/-- Pointwise comparison of the distances from every source compares the
set distances (Isabelle `dist_set_leq`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_set_leq`)][abdulaziz2025graphtraversalafp]. -/
theorem dist_set_leq (h : ∀ u ∈ U, distance G u v ≤ distance H u v) :
    distanceSet G U v ≤ distanceSet H U v :=
  le_distanceSet fun u hu => le_trans (distanceSet_le_distance hu) (h u hu)

/-- Pointwise equality of the distances from every source gives equality
of the set distances (Isabelle `dist_set_eq`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_set_eq`)][abdulaziz2025graphtraversalafp]. -/
theorem dist_set_eq (h : ∀ u ∈ U, distance G u v = distance H u v) :
    distanceSet G U v = distanceSet H U v :=
  le_antisymm (dist_set_leq fun u hu => (h u hu).le)
    (dist_set_leq fun u hu => (h u hu).ge)

/-- More sources can't increase the distance either; `distance_set_union`
in Isabelle is the union case.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_union`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_mono_set (h : U ⊆ W) :
    distanceSet G W v ≤ distanceSet G U v := by
  apply le_distanceSet
  exact fun u hu => distanceSet_le_distance (h hu)

theorem distanceSet_union_le : distanceSet G (U ∪ W) v ≤ distanceSet G U v :=
  distanceSet_mono_set Set.subset_union_left

theorem distanceSet_le_length (hp : VWalkBet G u p v) (hu : u ∈ U) :
    distanceSet G U v ≤ ((p.length - 1 : ℕ) : ℕ∞) :=
  le_trans (distanceSet_le_distance hu) (distance_le_length hp)

/-- The triangle inequality with a set of sources on the left. -/
theorem distanceSet_triangle :
    distanceSet G U w ≤ distanceSet G U v + distance G v w := by
  by_cases h : distanceSet G U v = ⊤
  · simp [h]
  obtain ⟨u, hu, hatt⟩ := distanceSet_attained h
  calc distanceSet G U w ≤ distance G u w := distanceSet_le_distance hu
    _ ≤ distance G u v + distance G v w := distance_triangle
    _ = distanceSet G U v + distance G v w := by rw [hatt]

/-- Crossing one edge raises the set distance by at most one
(`distance_set_neighbourhood`; the nonempty-source hypothesis there isn't
needed, since both sides are `⊤` for the empty set).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_neighbourhood`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_edge_le (h : (u, v) ∈ G) :
    distanceSet G U v ≤ distanceSet G U u + 1 :=
  le_trans distanceSet_triangle (by gcongr; exact distance_le_one_of_edge h)

/-- A vertex at finite, positive set distance has a predecessor one step
closer (`distance_set_parent'`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_parent'`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_parent (h0 : 0 < distanceSet G U v)
    (h : distanceSet G U v ≠ ⊤) :
    ∃ w, distanceSet G U w + 1 = distanceSet G U v ∧ (w, v) ∈ G := by
  obtain ⟨u, hu, hatt⟩ := distanceSet_attained h
  have hne : u ≠ v := by
    rintro rfl
    rw [← hatt] at h0
    -- the attaining distance is positive, but a vertex to itself is 0 or ⊤
    by_cases hv : u ∈ dVs G
    · rw [distance_eq_zero_iff.2 ⟨rfl, hv⟩] at h0
      exact lt_irrefl _ h0
    · exact h (by rw [← hatt]; exact distance_eq_top_of_not_mem_dVs_right hv)
  obtain ⟨w, hw, hedge⟩ := distance_parent (hatt ▸ h) hne
  refine ⟨w, le_antisymm ?_ (distanceSet_edge_le hedge), hedge⟩
  calc distanceSet G U w + 1 ≤ distance G u w + 1 := by
        gcongr
        exact distanceSet_le_distance hu
    _ = distanceSet G U v := by rw [hw, hatt]

/-- Set distance zero means a source that is present in the graph.  Isabelle's
`distance_set_0` assumes presence in `dVs G`; the statement here doesn't need
that hypothesis in advance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_set_0`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_eq_zero_iff :
    distanceSet G U v = 0 ↔ v ∈ U ∧ v ∈ dVs G := by
  constructor
  · intro h
    obtain ⟨u, hu, hatt⟩ := distanceSet_attained (G := G) (U := U) (v := v) (by simp [h])
    rw [h] at hatt
    obtain ⟨rfl, hv⟩ := distance_eq_zero_iff.1 hatt
    exact ⟨hu, hv⟩
  · rintro ⟨hv, hdv⟩
    exact le_antisymm
      (le_trans (distanceSet_le_distance hv)
        (distance_eq_zero_iff.2 ⟨rfl, hdv⟩).le)
      zero_le

/-- A shortest walk from an attaining source meets the source set only
at its starting vertex (`dist_not_inf'''`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`dist_not_inf'''`)][abdulaziz2025graphtraversalafp]. -/
theorem distanceSet_shortest_meets_only_at_source
    (h : distanceSet G U v ≠ ⊤) (hu : u ∈ U)
    (hatt : distance G u v = distanceSet G U v) :
    ∃ p, shortestPath G u (u :: p) v ∧ {x | x ∈ p} ∩ U = ∅ := by
  have _hu' := hu  -- the source states it, though attainment alone suffices here
  obtain ⟨p₀, hp⟩ := exists_shortestPath_of_ne_top (hatt ▸ h)
  obtain ⟨p, rfl⟩ := exists_cons_of_vwalkBet hp.2
  refine ⟨p, hp, ?_⟩
  have hD : distanceSet G U v = (p.length : ℕ∞) := by
    rw [← hatt, hp.1]
    simp
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxp, hxU⟩
  obtain ⟨p₁, p₂, hp_eq⟩ := List.append_of_mem hxp
  have hsuf : VWalkBet G x (x :: p₂) v := by
    apply vwalkBet_suffix (p₁ := u :: p₁)
    rw [hp_eq] at hp
    exact hp.2
  have hle : distanceSet G U v ≤ (p₂.length : ℕ∞) := by
    have := distanceSet_le_length hsuf hxU
    simpa using this
  rw [hD, hp_eq] at hle
  simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one] at hle
  have : p₁.length + (p₂.length + 1) ≤ p₂.length := by exact_mod_cast hle
  omega

/-- An attaining source for the endpoint of a shortest walk also attains
the set distance at every vertex of the walk (`distance_on_vwalk`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`distance_on_vwalk`)][abdulaziz2025graphtraversalafp]. -/
theorem distance_on_vwalk (hatt : distanceSet G U v = distance G u v)
    (hu : u ∈ U) (hp : shortestPath G u p v) (hw : w ∈ p) :
    distanceSet G U w = distance G u w := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hw
  have hpre : distance G u w = (p₁.length : ℕ∞) := by
    have := (shortestPath_prefix hp).1
    simpa using this
  have hsuf : distance G w v = (p₂.length : ℕ∞) := by
    have := (shortestPath_suffix hp).1
    simpa using this
  have hDv : distanceSet G U v = (p₁.length : ℕ∞) + p₂.length := by
    rw [hatt, hp.1]
    simp
  refine le_antisymm (distanceSet_le_distance hu) ?_
  have hle : (p₁.length : ℕ∞) + p₂.length ≤ distanceSet G U w + p₂.length := by
    rw [← hDv, ← hsuf]
    exact distanceSet_triangle
  have := (ENat.add_le_add_iff_right (by simp)).1 hle
  rwa [hpre]

/-- If a shortest walk passes through `x` (`shortest_path_dist_set_union`), and
every member of `W` is as far from `U` as `x` is, then adding `W` to the
sources shortens the distance to the endpoint by exactly the prefix.

The Lean proof computes both sides as natural numbers — the prefix and suffix
lengths — rather than following Isabelle's proof by contradiction in `enat`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Dist`,
`shortest_path_dist_set_union`)][abdulaziz2025graphtraversalafp]. -/
theorem shortest_path_dist_set_union {p₁ p₂ : List V}
    (hatt : distanceSet G U v = distance G u v) (hu : u ∈ U)
    (hp : shortestPath G u (p₁ ++ x :: p₂) v) (hx : x ∈ W)
    (hW : ∀ y ∈ W, distanceSet G U y = distance G u x) :
    distanceSet G (U ∪ W) v = distanceSet G U v - distance G u x := by
  have _hu' := hu  -- likewise, attainment is the hypothesis that does the work
  have hpre : distance G u x = (p₁.length : ℕ∞) := by
    have := (shortestPath_prefix hp).1
    simpa using this
  have hsuf : distance G x v = (p₂.length : ℕ∞) := by
    have := (shortestPath_suffix hp).1
    simpa using this
  have hDv : distanceSet G U v = (p₁.length : ℕ∞) + p₂.length := by
    rw [hatt, hp.1]
    simp
  have hmain : distanceSet G (U ∪ W) v = (p₂.length : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · exact le_trans (distanceSet_le_distance (Or.inr hx)) hsuf.le
    · apply le_distanceSet
      rintro y (hy | hy)
      · calc (p₂.length : ℕ∞) ≤ distanceSet G U v := by rw [hDv]; simp
          _ ≤ distance G y v := distanceSet_le_distance hy
      · have hle : (p₁.length : ℕ∞) + p₂.length ≤ p₁.length + distance G y v := by
          rw [← hDv, ← hpre, ← hW y hy]
          exact distanceSet_triangle
        exact (ENat.add_le_add_iff_left (by simp)).1 hle
  rw [hmain, hDv, hpre, ← Nat.cast_add, ← ENat.natCast_sub]
  congr 1
  omega

end Distance

/-! ## Breadth-first search

The BFS locale of `BFS_2.thy` fixes a pair-graph data structure, `Set2`
operations on its vertex sets, a graph, a set of sources, and the two
operations `expand_tree` and `next_frontier`, with four specifications for
those operations.  The proofs then run in a context carrying the BFS
hypotheses on the graph and sources.  `BFSData` and `BFSContext` keep that
split: the step, the fueled run, the invariants, the measure, and the initial
state belong to the data, and the context adds the five hypotheses
this module needs.

That split is also what makes the specification fields honest.  They keep
their Isabelle hypotheses, including the graph invariant for `G`, and the
data doesn't record that invariant anywhere else; it's the context's
`graph_inv` that discharges it when a proof applies a specification. -/

/-- The data for breadth-first search, corresponding to Isabelle's `BFS`
locale.  No implementations of `expand_tree` or `next_frontier` are assumed
beyond the four specification fields, exactly as in Isabelle.

Only `DecidableEq VSet` appears here, and only for the algorithm's own
represented test: `bfsFuel` runs while `current ≠ empty`, and `bfsMeasure`
asks the same question.  Nothing in BFS needs to compare vertices for
equality, and the graph ADT needs neither instance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, locale `BFS`,
including the `expand_tree` and `next_frontier` assumptions)][abdulaziz2025graphtraversalafp]. -/
structure BFSData (V AdjMap VSet : Type*) [DecidableEq VSet] where
  /-- The adjacency-map graph ADT (`Pair_Graph_Specs`). -/
  P : PairGraphData V AdjMap VSet
  /-- Union, intersection, and difference on `P`'s vertex sets.  BFS uses
  union; the field carries the whole `Set2` specification because that's
  what the Isabelle locale combines with the graph. -/
  set2 : Set2Ops V VSet P.vset.toSetData
  /-- The represented graph. -/
  G : AdjMap
  /-- The represented set of sources. -/
  srcs : VSet
  /-- Add the frontier's edges to undiscovered neighbours to the DAG. -/
  expand_tree : AdjMap → VSet → VSet → AdjMap
  /-- The undiscovered neighbours of the frontier. -/
  next_frontier : VSet → VSet → VSet
  expand_tree_invar : ∀ {tree : AdjMap} {frontier vis : VSet},
    P.graphInv tree → P.vset.invar frontier → P.vset.invar vis → P.graphInv G →
    P.graphInv (expand_tree tree frontier vis)
  expand_tree_abs : ∀ {tree : AdjMap} {frontier vis : VSet},
    P.graphInv tree → P.vset.invar frontier → P.vset.invar vis → P.graphInv G →
    P.digraphAbs (expand_tree tree frontier vis) =
      P.digraphAbs tree ∪
        {e | e.1 ∈ P.vset.tSet frontier ∧
          e.2 ∈ neighbourhood (P.digraphAbs G) e.1 \ P.vset.tSet vis}
  next_frontier_invar : ∀ {frontier vis : VSet},
    P.vset.invar frontier → P.vset.invar vis → P.graphInv G →
    P.vset.invar (next_frontier frontier vis)
  next_frontier_abs : ∀ {frontier vis : VSet},
    P.vset.invar frontier → P.vset.invar vis → P.graphInv G →
    P.vset.tSet (next_frontier frontier vis) =
      (⋃ u ∈ P.vset.tSet frontier, neighbourhood (P.digraphAbs G) u) \ P.vset.tSet vis

namespace BFSData

variable {V AdjMap VSet : Type*} [DecidableEq VSet]
  (D : BFSData V AdjMap VSet) {β : BFSState AdjMap VSet} {u v : V}

/-- Abstraction of a represented vertex set. -/
abbrev tSet : VSet → Set V := D.P.vset.tSet

/-- The abstract graph represented by `G`. -/
abbrev graph : DGraph V := D.P.digraphAbs D.G

/-- The abstract parents DAG of a state. -/
abbrev dag (β : BFSState AdjMap VSet) : DGraph V := D.P.digraphAbs β.parents

/-- The abstract source set. -/
abbrev sources : Set V := D.tSet D.srcs

/-- Distance from the sources in the abstract graph.  The invariants
below are stated with this abbreviation. -/
noncomputable abbrev dist (v : V) : ℕ∞ := distanceSet D.graph D.sources v

/-- The vertices reached so far. -/
abbrev discovered (β : BFSState AdjMap VSet) : Set V :=
  D.tSet β.visited ∪ D.tSet β.current

/-- One BFS iteration (`BFS_upd1`): the frontier joins the visited set, the
DAG gains the frontier's edges to undiscovered neighbours, and those
neighbours become the new frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_upd1`)][abdulaziz2025graphtraversalafp]. -/
def step (β : BFSState AdjMap VSet) : BFSState AdjMap VSet where
  visited := D.set2.union β.visited β.current
  parents := D.expand_tree β.parents β.current (D.set2.union β.visited β.current)
  current := D.next_frontier β.current (D.set2.union β.visited β.current)

/-- BFS with explicit fuel.  The test is on represented sets, as in Isabelle:
the loop runs while `current ≠ empty`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, function
`BFS`)][abdulaziz2025graphtraversalafp]; the explicit fuel is this module's rendering. -/
def bfsFuel : ℕ → BFSState AdjMap VSet → BFSState AdjMap VSet
  | 0, β => β
  | n + 1, β => if β.current ≠ D.P.vset.empty then bfsFuel n (D.step β) else β

/-- The explicit measure that sizes the fuel: undiscovered vertices of
the graph, plus one when there is a frontier to process.  A flag is
enough here; the argument never needs the size of the frontier. -/
noncomputable def bfsMeasure (β : BFSState AdjMap VSet) : ℕ :=
  (dVs D.graph \ D.discovered β).ncard +
    (if β.current = D.P.vset.empty then 0 else 1)

/-- Breadth-first search with measure-sized fuel.  The fuel is
`bfsMeasure β + 1`, so `Set.ncard` makes this noncomputable even though
`bfsFuel` computes from the data.  The termination theorem below shows
that this is always enough from a well-formed state whose sets sit inside
the graph.  Outside that proved class the function still runs the fueled
steps, truncating if they don't reach an empty frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`, function
`BFS`)][abdulaziz2025graphtraversalafp]; the measure-sized fuel is this module's rendering. -/
noncomputable def bfs (β : BFSState AdjMap VSet) : BFSState AdjMap VSet :=
  D.bfsFuel (D.bfsMeasure β + 1) β

/-- The initial state: empty DAG, the sources as the frontier, nothing
visited.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`initial_state`)][abdulaziz2025graphtraversalafp]. -/
def initialState : BFSState AdjMap VSet where
  parents := D.P.adjmap.empty
  current := D.srcs
  visited := D.P.vset.empty

/-! ### The eleven invariants

Six of these carry descriptive names in `BFS_2.thy`; `invar_3_1`,
`invar_3_2`, `invar_3_3`, `invar_current_reachable`, and
`invar_current_no_out` are the five further predicates there.
Isabelle happens
to define the last two inside its hypotheses context, although neither
definition uses a hypothesis; here all eleven sit on `BFSData`, where their
graph and sources abbreviations already live. -/

/-- Representation invariants, and finiteness of the two represented sets.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_well_formed`)][abdulaziz2025graphtraversalafp]. -/
def invar_well_formed (β : BFSState AdjMap VSet) : Prop :=
  D.P.vset.invar β.visited ∧ D.P.vset.invar β.current ∧
    D.P.graphInv β.parents ∧ (D.tSet β.current).Finite ∧ (D.tSet β.visited).Finite

/-- The DAG sits inside the graph, and every set in sight sits inside its
vertices; the sources are always reached.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_subsets`)][abdulaziz2025graphtraversalafp]. -/
def invar_subsets (β : BFSState AdjMap VSet) : Prop :=
  D.dag β ⊆ D.graph ∧ D.tSet β.visited ⊆ dVs D.graph ∧
    D.tSet β.current ⊆ dVs D.graph ∧ dVs (D.dag β) ⊆ D.discovered β ∧
    D.sources ⊆ D.discovered β

/-- The frontier is exactly one distance level.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_1`)][abdulaziz2025graphtraversalafp]. -/
def invar_3_1 (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ D.tSet β.current, ∀ u, u ∈ D.tSet β.current ↔ D.dist v = D.dist u

/-- Reached vertices are no farther from the sources than the frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_2`)][abdulaziz2025graphtraversalafp]. -/
def invar_3_2 (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ D.tSet β.current, ∀ u ∈ D.discovered β, D.dist u ≤ D.dist v

/-- Visited vertices have no undiscovered neighbours.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_3`)][abdulaziz2025graphtraversalafp]. -/
def invar_3_3 (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ D.tSet β.visited, neighbourhood D.graph v ⊆ D.discovered β

/-- Reached vertices are at finite distance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_reachable`)][abdulaziz2025graphtraversalafp]. -/
def invar_current_reachable (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ D.discovered β, D.dist v < ⊤

/-- The DAG has no edges leaving the frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_no_out`)][abdulaziz2025graphtraversalafp]. -/
def invar_current_no_out (β : BFSState AdjMap VSet) : Prop :=
  ∀ u ∈ D.tSet β.current, ∀ v, (u, v) ∉ D.dag β

/-- Nothing closer than a reached vertex remains unreached.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_bounded`)][abdulaziz2025graphtraversalafp]. -/
def invar_dist_bounded (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ D.discovered β, ∀ u, D.dist u ≤ D.dist v → u ∈ D.discovered β

/-- Any walk from a reached vertex to an unreached one crosses the current
frontier.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_goes_through_current`)][abdulaziz2025graphtraversalafp]. -/
def invar_goes_through_current (β : BFSState AdjMap VSet) : Prop :=
  ∀ u ∈ D.discovered β, ∀ v, v ∉ D.discovered β →
    ∀ p, VWalkBet D.graph u p v → {x | x ∈ p} ∩ D.tSet β.current ≠ ∅

/-- Non-source vertices that have been reached have the same distance from
the sources in the DAG as in the graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist`)][abdulaziz2025graphtraversalafp]. -/
def invar_dist (β : BFSState AdjMap VSet) : Prop :=
  ∀ v ∈ dVs D.graph \ D.sources, v ∈ D.discovered β →
    D.dist v = distanceSet (D.dag β) D.sources v

/-- Every DAG walk from a source is shortest in the graph: its edge count is
the distance of its endpoint from the sources.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_parents_shortest_paths`)][abdulaziz2025graphtraversalafp]. -/
def invar_parents_shortest_paths (β : BFSState AdjMap VSet) : Prop :=
  ∀ u ∈ D.sources, ∀ p v, VWalkBet (D.dag β) u p v →
    ((p.length - 1 : ℕ) : ℕ∞) = D.dist v

/-! ### Facts that need no hypotheses

The visited component of a step follows from `Set2` alone, and the fueled run
is some number of plain iterations whatever the graph is like.  The frontier
and DAG components are different: the four specifications are conditional on
the graph invariant, so those lemmas wait for the context below. -/

/-- Under the set invariant, "not the empty representation" and "nonempty
abstraction" are the same thing.  This is what makes the represented-set
test in `bfsFuel` mean what the algorithm intends; Isabelle gets the same
fact from `Set_Choose.emptyD`.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `Pair_Graph_Specs`,
`emptyD`)][abdulaziz2025graphtraversalafp]. -/
private theorem tSet_eq_empty_iff {s : VSet} (h : D.P.vset.invar s) :
    D.tSet s = ∅ ↔ s = D.P.vset.empty := by
  constructor
  · intro hempty
    by_contra hne
    have hsel : D.P.vset.sel s ∈ D.tSet s :=
      (D.P.vset.set_isin h).1 (D.P.vset.choose hne)
    rw [hempty] at hsel
    exact hsel
  · rintro rfl
    exact D.P.vset.set_empty

private theorem dag_initialState : D.dag D.initialState = ∅ := by
  ext ⟨u, v⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have h2 : D.P.vset.isin (D.P.neighb D.P.adjmap.empty u) v = true := h
  unfold PairGraphData.neighb at h2
  rw [D.P.adjmap.lookup_empty] at h2
  simp only [Option.getD_none] at h2
  have := (D.P.vset.set_isin D.P.vset.invar_empty).1 h2
  rw [D.P.vset.set_empty] at this
  exact this

private theorem graphInv_initialState : D.P.graphInv D.initialState.parents := by
  constructor
  · exact D.P.adjmap.invar_empty
  · intro v s h
    simp [initialState, D.P.adjmap.lookup_empty] at h

private theorem lookup_ne_none_of_mem_graph (h : (u, v) ∈ D.graph) :
    D.P.adjmap.lookup D.G u ≠ none := by
  intro hnone
  have h2 : D.P.vset.isin (D.P.neighb D.G u) v = true := h
  unfold PairGraphData.neighb at h2
  rw [hnone] at h2
  simp only [Option.getD_none] at h2
  have := (D.P.vset.set_isin D.P.vset.invar_empty).1 h2
  rw [D.P.vset.set_empty] at this
  exact this

theorem step_visited (h : D.invar_well_formed β) :
    D.tSet (D.step β).visited = D.discovered β :=
  D.set2.set_union h.1 h.2.1

theorem discovered_step (h : D.invar_well_formed β) :
    D.discovered (D.step β) = D.discovered β ∪ D.tSet (D.step β).current := by
  change D.tSet (D.step β).visited ∪ _ = _
  rw [D.step_visited h]

private theorem bfsFuel_of_current_empty (h : β.current = D.P.vset.empty) (n : ℕ) :
    D.bfsFuel n β = β := by
  cases n with
  | zero => rfl
  | succ n => simp [bfsFuel, h]

/-- The fueled run is some number of plain iterations — the fuel and the
represented-set test don't do anything else.  Correctness is then a statement
about iterates. -/
theorem bfsFuel_eq_iterate (n : ℕ) (β : BFSState AdjMap VSet) :
    ∃ j ≤ n, D.bfsFuel n β = (D.step)^[j] β := by
  induction n generalizing β with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      by_cases hcur : β.current ≠ D.P.vset.empty
      · obtain ⟨j, hj, h_eq⟩ := ih (D.step β)
        refine ⟨j + 1, by omega, ?_⟩
        have hstep : D.bfsFuel (n + 1) β = D.bfsFuel n (D.step β) := by
          simp [bfsFuel, hcur]
        rw [hstep, h_eq, Function.iterate_succ_apply]
      · refine ⟨0, Nat.zero_le _, ?_⟩
        have hempty : β.current = D.P.vset.empty := of_not_not hcur
        simp [D.bfsFuel_of_current_empty hempty]

/-! ### Call and return conditions, and fuel stability

These lemmas sit on `BFSData`, before any of the five context
hypotheses about the graph and sources are available, and the data's
four conditional operation specifications aren't used either.  Fuel
stability is what lets a run with one sufficient fuel bound be
identified with a run with any other. -/

/-- The recursive-call condition (`BFS_call_1_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_call_1_conds`)][abdulaziz2025graphtraversalafp]. -/
abbrev BFS_call_1_conds (β : BFSState AdjMap VSet) : Prop :=
  β.current ≠ D.P.vset.empty

/-- The return condition (`BFS_ret_1_conds`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_ret_1_conds`)][abdulaziz2025graphtraversalafp]. -/
abbrev BFS_ret_1_conds (β : BFSState AdjMap VSet) : Prop :=
  β.current = D.P.vset.empty

/-- Every state meets the call condition or the return condition
(`BFS_cases`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_cases`)][abdulaziz2025graphtraversalafp]. -/
theorem BFS_cases {P : Prop} {β : BFSState AdjMap VSet}
    (hcall : D.BFS_call_1_conds β → P) (hret : D.BFS_ret_1_conds β → P) : P := by
  by_cases h : β.current = D.P.vset.empty
  · exact hret h
  · exact hcall h

/-- Fuel adds by running the two amounts in sequence. -/
theorem bfsFuel_add (n k : ℕ) (β : BFSState AdjMap VSet) :
    D.bfsFuel (n + k) β = D.bfsFuel k (D.bfsFuel n β) := by
  induction n generalizing β with
  | zero => simp [bfsFuel]
  | succ n ih =>
      by_cases hcur : β.current ≠ D.P.vset.empty
      · have h₁ : D.bfsFuel (n + 1 + k) β = D.bfsFuel (n + k) (D.step β) := by
          rw [show n + 1 + k = (n + k) + 1 by omega]
          simp [bfsFuel, hcur]
        have h₂ : D.bfsFuel (n + 1) β = D.bfsFuel n (D.step β) := by
          simp [bfsFuel, hcur]
        rw [h₁, h₂, ih]
      · have hempty : β.current = D.P.vset.empty := of_not_not hcur
        simp [D.bfsFuel_of_current_empty hempty]

/-- More fuel doesn't change a run that has already reached an empty
frontier. -/
theorem bfsFuel_eq_of_le_of_current_empty {n m : ℕ} {β : BFSState AdjMap VSet}
    (h : (D.bfsFuel n β).current = D.P.vset.empty) (hnm : n ≤ m) :
    D.bfsFuel m β = D.bfsFuel n β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [D.bfsFuel_add, D.bfsFuel_of_current_empty h]

/-- Any two amounts of fuel that both finish the run give the same
state. -/
theorem bfsFuel_eq_of_current_empty {n m : ℕ} {β : BFSState AdjMap VSet}
    (hn : (D.bfsFuel n β).current = D.P.vset.empty)
    (hm : (D.bfsFuel m β).current = D.P.vset.empty) :
    D.bfsFuel n β = D.bfsFuel m β := by
  rcases le_total n m with h | h
  · exact (D.bfsFuel_eq_of_le_of_current_empty hn h).symm
  · exact D.bfsFuel_eq_of_le_of_current_empty hm h

/-- A predicate preserved by every call step is preserved by any fueled
run, including one that stops early. -/
theorem bfsFuel_preserves {Q : BFSState AdjMap VSet → Prop}
    (hstep : ∀ β, D.BFS_call_1_conds β → Q β → Q (D.step β))
    {β : BFSState AdjMap VSet} (hQ : Q β) (n : ℕ) : Q (D.bfsFuel n β) := by
  induction n generalizing β with
  | zero => exact hQ
  | succ n ih =>
      by_cases hcur : β.current ≠ D.P.vset.empty
      · have h₁ : D.bfsFuel (n + 1) β = D.bfsFuel n (D.step β) := by
          simp [bfsFuel, hcur]
        rw [h₁]
        exact ih (hstep β hcur hQ)
      · rw [D.bfsFuel_of_current_empty (of_not_not hcur)]
        exact hQ

end BFSData

/-- Breadth-first search data together with the five hypotheses this
module needs, keeping the relative order of the corresponding
hypotheses in Isabelle's `BFS_axiom` context (`BFS_2.thy`).

`srcs_subset` is the source condition for correctness: every abstract
source lies in `dVs (P.digraphAbs G)`.  It doesn't ask for a source to
exist, so empty sources are covered by the level characterization and
the correctness theorems below.  Neighbourhood finiteness isn't a field
either, because `graph_inv` makes each abstract neighbourhood sit
inside the abstraction of a represented vertex set, and `finite_vsets`
makes that abstraction finite; `neighbourhood_graph_finite` records the
local derivation, since this module doesn't import `Represented.Graph`.

The step abstraction, the invariants, termination, and correctness run
below; dot notation reaches the `BFSData` definitions above through
this inheritance.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_axiom`)][abdulaziz2025graphtraversalafp]. -/
structure BFSContext (V AdjMap VSet : Type*) [DecidableEq VSet]
    extends BFSData V AdjMap VSet where
  graph_inv : P.graphInv G
  finite_graph : P.finiteGraph G
  finite_vsets : P.finiteVSets
  srcs_subset : P.vset.tSet srcs ⊆ dVs (P.digraphAbs G)
  srcs_invar : P.vset.invar srcs

namespace BFSContext

variable {V AdjMap VSet : Type*} [DecidableEq VSet]
  (C : BFSContext V AdjMap VSet) {β : BFSState AdjMap VSet} {u v : V}

/-! ### Abstraction facts about one step -/

/-- Each abstract neighbourhood is finite.  Under `graph_inv`, the raw
membership test that defines the abstract graph agrees with membership
in the stored (or default empty) vertex set, and `finite_vsets` applies
to that set.  This is the small piece of `PairGraphData.finite_vertices`
that BFS needs, proved here rather than importing `Represented.Graph`. -/
private theorem neighbourhood_graph_finite (u : V) :
    (neighbourhood C.graph u).Finite := by
  have hinvar : C.P.vset.invar (C.P.neighb C.G u) := by
    unfold PairGraphData.neighb
    cases h : C.P.adjmap.lookup C.G u with
    | none => exact C.P.vset.invar_empty
    | some s => exact C.graph_inv.2 u s h
  apply Set.Finite.subset (C.finite_vsets (C.P.neighb C.G u))
  intro v hv
  exact (C.P.vset.set_isin hinvar).1 hv

/-- The abstract graph has finitely many vertices: finitely many vertices
have stored neighbourhoods, and each neighbourhood is finite by
`neighbourhood_graph_finite`. -/
theorem finite_dVs_graph : (dVs C.graph).Finite := by
  have hdom : {u | C.P.adjmap.lookup C.G u ≠ none}.Finite := C.finite_graph
  apply Set.Finite.subset
    (hdom.union (hdom.biUnion fun u _ => C.neighbourhood_graph_finite u))
  rintro x ⟨y, h | h⟩
  · exact Or.inl (C.lookup_ne_none_of_mem_graph h)
  · exact Or.inr (Set.mem_biUnion (C.lookup_ne_none_of_mem_graph h) h)

theorem step_current (h : C.invar_well_formed β) :
    C.tSet (C.step β).current =
      (⋃ u ∈ C.tSet β.current, neighbourhood C.graph u) \ C.discovered β := by
  have h₁ := C.next_frontier_abs h.2.1 (C.set2.invar_union h.1 h.2.1) C.graph_inv
  rw [C.set2.set_union h.1 h.2.1] at h₁
  exact h₁

theorem step_dag (h : C.invar_well_formed β) :
    C.dag (C.step β) = C.dag β ∪
      {e | e.1 ∈ C.tSet β.current ∧
        e.2 ∈ neighbourhood C.graph e.1 \ C.discovered β} := by
  change C.P.digraphAbs (C.expand_tree β.parents β.current _) = _
  rw [C.expand_tree_abs h.2.2.1 h.2.1 (C.set2.invar_union h.1 h.2.1) C.graph_inv,
    C.set2.set_union h.1 h.2.1]

theorem invar_well_formed_step (h : C.invar_well_formed β) :
    C.invar_well_formed (C.step β) := by
  have hunion : C.P.vset.invar (C.set2.union β.visited β.current) :=
    C.set2.invar_union h.1 h.2.1
  exact ⟨hunion, C.next_frontier_invar h.2.1 hunion C.graph_inv,
    C.expand_tree_invar h.2.2.1 h.2.1 hunion C.graph_inv,
    C.finite_vsets _, C.finite_vsets _⟩

private theorem exists_edge_of_mem_step_current (h : C.invar_well_formed β)
    (hv : v ∈ C.tSet (C.step β).current) :
    ∃ u ∈ C.tSet β.current, (u, v) ∈ C.graph ∧ v ∉ C.discovered β := by
  rw [C.step_current h] at hv
  obtain ⟨u, hu, hedge⟩ := Set.mem_iUnion₂.1 hv.1
  exact ⟨u, hu, hedge, hv.2⟩

private theorem mem_step_current (h : C.invar_well_formed β)
    (hu : u ∈ C.tSet β.current) (hedge : (u, v) ∈ C.graph)
    (hv : v ∉ C.discovered β) : v ∈ C.tSet (C.step β).current := by
  rw [C.step_current h]
  exact ⟨Set.mem_iUnion₂.2 ⟨u, hu, hedge⟩, hv⟩

private theorem not_discovered_of_mem_step_current (h : C.invar_well_formed β)
    (hv : v ∈ C.tSet (C.step β).current) : v ∉ C.discovered β :=
  (C.exists_edge_of_mem_step_current h hv).choose_spec.2.2

theorem invar_subsets_step (h : C.invar_well_formed β) (hS : C.invar_subsets β) :
    C.invar_subsets (C.step β) := by
  obtain ⟨hdag, hvis, hcur, hdVs, hsrcs⟩ := hS
  have hdag' : C.dag (C.step β) ⊆ C.graph := by
    rw [C.step_dag h]
    rintro ⟨a, b⟩ (he | ⟨-, he, -⟩)
    · exact hdag he
    · exact he
  have hvis' : C.tSet (C.step β).visited ⊆ dVs C.graph := by
    rw [C.step_visited h]
    exact Set.union_subset hvis hcur
  have hcur' : C.tSet (C.step β).current ⊆ dVs C.graph := by
    intro x hx
    obtain ⟨a, -, hedge, -⟩ := C.exists_edge_of_mem_step_current h hx
    exact dVs_right_of_edge hedge
  refine ⟨hdag', hvis', hcur', ?_, ?_⟩
  · rintro x ⟨y, he | he⟩
    · rw [C.step_dag h] at he
      rcases he with he | ⟨hx, hedge, -⟩
      · exact Or.inl (by rw [C.step_visited h]; exact hdVs ⟨y, Or.inl he⟩)
      · exact Or.inl (by rw [C.step_visited h]; exact Or.inr hx)
    · rw [C.step_dag h] at he
      rcases he with he | ⟨hy, hedge, hx⟩
      · exact Or.inl (by rw [C.step_visited h]; exact hdVs ⟨y, Or.inr he⟩)
      · exact Or.inr (C.mem_step_current h hy hedge hx)
  · intro x hx
    exact Or.inl (by rw [C.step_visited h]; exact hsrcs hx)

/-! ### The distance invariant

This invariant gets a one-step preservation proof in its own right.
The key step is `dist_current_plus_1_new`: a newly discovered vertex
is precisely one farther than the frontier vertex that discovered it. -/

/-- A vertex newly discovered from the
frontier sits exactly one level beyond its discoverer, given that
nothing closer than a reached vertex was unreached.  Well-formedness
and `invar_dist_bounded` are all the direct argument uses. -/
private theorem dist_current_plus_1_new' (h : C.invar_well_formed β)
    (hB : C.invar_dist_bounded β)
    {v' v : V} (hedge : (v', v) ∈ C.graph) (hv' : v' ∈ C.tSet β.current)
    (hv : v ∈ C.tSet (C.step β).current) :
    C.dist v = C.dist v' + 1 := by
  refine le_antisymm (distanceSet_edge_le hedge) ?_
  by_contra hnot
  have hnot : C.dist v < C.dist v' + 1 := lt_of_not_ge hnot
  have hle : C.dist v ≤ C.dist v' := enat_le_of_lt_add_one hnot
  exact C.not_discovered_of_mem_step_current h hv (hB v' (Or.inr hv') v hle)

/-- The same equality in Isabelle's form (`dist_current_plus_1_new`),
including the subset hypothesis that the
direct argument doesn't need.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`dist_current_plus_1_new`)][abdulaziz2025graphtraversalafp]. -/
theorem dist_current_plus_1_new (h : C.invar_well_formed β)
    (_hS : C.invar_subsets β) (hB : C.invar_dist_bounded β)
    {v' v : V} (hedge : (v', v) ∈ C.graph) (hv' : v' ∈ C.tSet β.current)
    (hv : v ∈ C.tSet (C.step β).current) :
    C.dist v = C.dist v' + 1 :=
  C.dist_current_plus_1_new' h hB hedge hv' hv

private theorem invar_dist_step_unconditional
    (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (hB : C.invar_dist_bounded β) (hD : C.invar_dist β) :
    C.invar_dist (C.step β) := by
  intro v hv hvdis
  have hS' := C.invar_subsets_step h hS
  have hold : C.dag β ⊆ C.dag (C.step β) := by
    rw [C.step_dag h]
    exact Set.subset_union_left
  refine le_antisymm (distanceSet_mono_graph hS'.1) ?_
  by_cases holdis : v ∈ C.discovered β
  · rw [hD v hv holdis]
    exact distanceSet_mono_graph hold
  · have hvcur : v ∈ C.tSet (C.step β).current := by
      rw [C.discovered_step h] at hvdis
      exact (Set.mem_union _ _ _).1 hvdis |>.resolve_left holdis
    obtain ⟨v', hv'cur, hedge, -⟩ := C.exists_edge_of_mem_step_current h hvcur
    have hedge' : (v', v) ∈ C.dag (C.step β) := by
      rw [C.step_dag h]
      exact Or.inr ⟨hv'cur, hedge, holdis⟩
    have hdist : C.dist v = C.dist v' + 1 :=
      C.dist_current_plus_1_new h hS hB hedge hv'cur hvcur
    have hv' : distanceSet (C.dag (C.step β)) C.sources v' ≤ C.dist v' := by
      by_cases hsrc : v' ∈ C.sources
      · rw [distanceSet_eq_zero_iff.2 ⟨hsrc, dVs_left_of_edge hedge'⟩]
        exact zero_le
      · have := hD v' ⟨hS.2.2.1 hv'cur, hsrc⟩ (Or.inr hv'cur)
        rw [this]
        exact distanceSet_mono_graph hold
    calc distanceSet (C.dag (C.step β)) C.sources v
        ≤ distanceSet (C.dag (C.step β)) C.sources v' + 1 :=
          distanceSet_edge_le hedge'
      _ ≤ C.dist v' + 1 := by gcongr
      _ = C.dist v := hdist.symm

/-- One BFS iteration preserves `invar_dist`
(`invar_dist_holds_upd1_new`), given well-formedness, the subset
invariant, and `invar_dist_bounded`.  The branch condition is
Isabelle's,
although the argument doesn't need it — a step from an empty frontier
discovers nothing, and the unconditional version is what the iterate
proof below uses.

For a newly discovered vertex, its graph distance is its discoverer's
plus one, the discoverer already had the right distance in the old DAG
(or is a source, at distance zero in the new DAG thanks to the new
edge), and enlarging the DAG can only help.  The reverse inequality is
`distanceSet_mono_graph`, since the DAG sits inside the graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_holds_upd1_new`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_dist_step (_hcall : β.current ≠ C.P.vset.empty)
    (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (hB : C.invar_dist_bounded β) (hD : C.invar_dist β) :
    C.invar_dist (C.step β) :=
  C.invar_dist_step_unconditional h hS hB hD


/-! ### The remaining one-step invariant proofs

The eight public preservation theorems below have Isabelle's hypotheses
exactly, including the call condition where the source states it; a
hypothesis the direct argument doesn't need keeps its place with an
underscore name.  Five of them wrap a private primed engine that drops
exactly those unused hypotheses.  That split matters later: the public
forms preserve the correspondence with `BFS_2.thy`, while the engines let
the individual whole-run theorems carry only the named invariants their
preservation closes over.  The arguments themselves work at the level
of distances rather than following the automation.
`dist_current_plus_1_new` says every new frontier vertex sits one level
beyond its discoverer, `invar_3_1` says the old frontier is
one whole level, and `distanceSet_parent` supplies a predecessor for any
vertex on the next level.  Those three facts are most of the content. -/

private theorem discovered_subset_discovered_step (h : C.invar_well_formed β) :
    C.discovered β ⊆ C.discovered (C.step β) := by
  intro x hx
  rw [C.discovered_step h]
  exact Or.inl hx

private theorem mem_discovered_step (h : C.invar_well_formed β) {x : V}
    (hx : x ∈ C.discovered (C.step β)) :
    x ∈ C.discovered β ∨ x ∈ C.tSet (C.step β).current := by
  rwa [C.discovered_step h] at hx

private theorem enat_cancel_add_one' {a b : ℕ∞} (h : a + 1 = b + 1) : a = b :=
  le_antisymm ((ENat.add_le_add_iff_right (by simp)).1 h.le)
    ((ENat.add_le_add_iff_right (by simp)).1 h.ge)

private theorem dist_eq_of_mem_current (h31 : C.invar_3_1 β) {a b : V}
    (ha : a ∈ C.tSet β.current) (hb : b ∈ C.tSet β.current) :
    C.dist a = C.dist b :=
  (h31 a ha b).1 hb

/-- A new frontier vertex together with a discoverer and the distance
equation for that pair, which is the form in which the proofs below use
`dist_current_plus_1_new`. -/
private theorem exists_dist_eq_of_mem_step_current (h : C.invar_well_formed β)
    (hB : C.invar_dist_bounded β)
    (hv : v ∈ C.tSet (C.step β).current) :
    ∃ a ∈ C.tSet β.current, (a, v) ∈ C.graph ∧ C.dist v = C.dist a + 1 := by
  obtain ⟨a, ha, hedge, -⟩ := C.exists_edge_of_mem_step_current h hv
  exact ⟨a, ha, hedge, C.dist_current_plus_1_new' h hB hedge ha hv⟩

/-- One step preserves `invar_current_reachable`: a neighbour of a
vertex at finite distance is itself at finite distance.  Neither the
call condition nor the subset invariant plays a part. -/
private theorem invar_current_reachable_step' (h : C.invar_well_formed β)
    (hR : C.invar_current_reachable β) :
    C.invar_current_reachable (C.step β) := by
  intro v hv
  rcases C.mem_discovered_step h hv with hv | hv
  · exact hR v hv
  · obtain ⟨a, ha, hedge, -⟩ := C.exists_edge_of_mem_step_current h hv
    refine lt_of_le_of_lt (distanceSet_edge_le hedge) ?_
    rw [ENat.add_lt_top]
    exact ⟨hR a (Or.inr ha), by simp⟩

/-- One step preserves `invar_current_reachable`, in Isabelle's form
(`invar_current_reachable_holds_upd1`, `BFS_2.thy:431`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_reachable_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_current_reachable_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β)
    (hR : C.invar_current_reachable β) :
    C.invar_current_reachable (C.step β) :=
  C.invar_current_reachable_step' h hR

/-- One step preserves `invar_3_1`, so the new frontier is again one
whole distance level.

Every new vertex is one level beyond its discoverer, and the old frontier
was one level, which gives one direction.  For the other, a vertex at the
new level has a predecessor a level below it; the old `invar_3_1` puts that
predecessor in the old frontier, `invar_3_2` keeps the vertex itself out of
the old discovered set, and the step therefore discovers it. -/
private theorem invar_3_1_step' (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) :
    C.invar_3_1 (C.step β) := by
  intro v hv u
  obtain ⟨a, ha, -, hvdist⟩ := C.exists_dist_eq_of_mem_step_current h hB hv
  constructor
  · intro hu
    obtain ⟨b, hb, -, hudist⟩ := C.exists_dist_eq_of_mem_step_current h hB hu
    rw [hvdist, hudist, C.dist_eq_of_mem_current h31 ha hb]
  · intro hdist
    have hudist : C.dist u = C.dist a + 1 := by rw [← hdist, hvdist]
    have hafin : C.dist a ≠ ⊤ := ne_top_of_lt (hR a (Or.inr ha))
    obtain ⟨w, hw, hedge⟩ := distanceSet_parent
      (show 0 < C.dist u by rw [hudist]; simp)
      (show C.dist u ≠ ⊤ by rw [hudist]; simp [hafin])
    have hwcur : w ∈ C.tSet β.current := by
      have hwa : C.dist w = C.dist a :=
        enat_cancel_add_one' (hw.trans hudist)
      exact (h31 a ha w).2 hwa.symm
    refine C.mem_step_current h hwcur hedge (fun hudis => ?_)
    have hle := h32 a ha u hudis
    rw [hudist] at hle
    exact absurd hle (not_le.2 ((ENat.lt_add_one_iff hafin).2 le_rfl))

/-- One step preserves `invar_3_1`, in Isabelle's form
(`invar_3_1_holds_upd1_new`, `BFS_2.thy:512`).  The call condition and
the subset invariant are retained there; the distance argument above
needs neither.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_1_holds_upd1_new`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_3_1_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β) (h31 : C.invar_3_1 β)
    (h32 : C.invar_3_2 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) :
    C.invar_3_1 (C.step β) :=
  C.invar_3_1_step' h h31 h32 hB hR

/-- One step preserves `invar_3_2`: old vertices were no farther than
the old frontier, and new ones all sit on the next level. -/
private theorem invar_3_2_step' (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) :
    C.invar_3_2 (C.step β) := by
  intro v hv u hu
  rcases C.mem_discovered_step h hu with hu | hu
  · obtain ⟨a, ha, -, hvdist⟩ := C.exists_dist_eq_of_mem_step_current h hB hv
    rw [hvdist]
    exact le_trans (h32 a ha u hu) (by simp)
  · have h31' := C.invar_3_1_step' h h31 h32 hB hR
    exact (C.dist_eq_of_mem_current h31' hv hu).ge

/-- One step preserves `invar_3_2`, in Isabelle's form
(`invar_3_2_holds_upd1_new`, `BFS_2.thy:593`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_2_holds_upd1_new`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_3_2_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β) (h31 : C.invar_3_1 β)
    (h32 : C.invar_3_2 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) :
    C.invar_3_2 (C.step β) :=
  C.invar_3_2_step' h h31 h32 hB hR

/-- One step preserves `invar_3_3`: neighbours of old visited vertices
were discovered already, and the step discovers every other neighbour
of the old frontier. -/
private theorem invar_3_3_step' (h : C.invar_well_formed β)
    (h33 : C.invar_3_3 β) :
    C.invar_3_3 (C.step β) := by
  intro v hv x hedge
  rw [C.step_visited h] at hv
  rcases hv with hvis | hcur
  · exact C.discovered_subset_discovered_step h (h33 v hvis hedge)
  · by_cases hx : x ∈ C.discovered β
    · exact C.discovered_subset_discovered_step h hx
    · exact Or.inr (C.mem_step_current h hcur hedge hx)

/-- One step preserves `invar_3_3`, in Isabelle's form
(`invar_3_3_holds_upd1`, `BFS_2.thy:633`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_3_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_3_3_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β)
    (h33 : C.invar_3_3 β) :
    C.invar_3_3 (C.step β) :=
  C.invar_3_3_step' h h33

/-- One step preserves `invar_dist_bounded`.  A vertex strictly closer
than a new frontier vertex is no farther than that vertex's discoverer,
so the old invariant had discovered it; a vertex at exactly the new
level belongs to the new frontier by the new `invar_3_1`.  Neither the
call condition, the subset invariant, nor `invar_3_3` does any work. -/
private theorem invar_dist_bounded_step' (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) :
    C.invar_dist_bounded (C.step β) := by
  intro v hv u hle
  rcases C.mem_discovered_step h hv with hv | hv
  · exact C.discovered_subset_discovered_step h (hB v hv u hle)
  · obtain ⟨a, ha, -, hvdist⟩ := C.exists_dist_eq_of_mem_step_current h hB hv
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine C.discovered_subset_discovered_step h (hB a (Or.inr ha) u ?_)
      apply enat_le_of_lt_add_one
      rwa [hvdist] at hlt
    · have h31' := C.invar_3_1_step' h h31 h32 hB hR
      exact Or.inr ((h31' v hv u).2 heq.symm)

/-- One step preserves `invar_dist_bounded`, in Isabelle's form
(`invar_dist_bounded_holds_upd1`, `BFS_2.thy:641`), where `invar_3_3`
keeps its place in the hypotheses.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_bounded_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_dist_bounded_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β) (h31 : C.invar_3_1 β)
    (h32 : C.invar_3_2 β) (_h33 : C.invar_3_3 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) :
    C.invar_dist_bounded (C.step β) :=
  C.invar_dist_bounded_step' h h31 h32 hB hR

/-- A walk that starts inside a set and visits a vertex outside it crosses
the boundary along one of its edges. -/
private theorem exists_crossing_edge_of_vwalk_cons {H : DGraph V} {S : Set V} :
    ∀ {p : List V} {a : V}, VWalk H (a :: p) → a ∈ S →
      (∃ y ∈ a :: p, y ∉ S) →
      ∃ x ∈ a :: p, ∃ y ∈ a :: p, x ∈ S ∧ y ∉ S ∧ (x, y) ∈ H := by
  intro p
  induction p with
  | nil =>
      intro a _ ha ⟨y, hy, hyS⟩
      simp only [List.mem_singleton] at hy
      exact absurd (hy.symm ▸ ha) hyS
  | cons b p ih =>
      intro a h ha hex
      rw [vwalk_cons_cons_iff] at h
      by_cases hb : b ∈ S
      · obtain ⟨x, hx, y, hy, hxS, hyS, hedge⟩ := ih h.2 hb (by
          obtain ⟨y, hy, hyS⟩ := hex
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd ha hyS
          · exact ⟨y, hy, hyS⟩)
        exact ⟨x, List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy,
          hxS, hyS, hedge⟩
      · exact ⟨a, by simp, b, by simp, ha, hb, h.1⟩

private theorem exists_crossing_edge_of_vwalkBet {H : DGraph V} {S : Set V}
    {a b : V} {p : List V} (h : VWalkBet H a p b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ p, ∃ y ∈ p, x ∈ S ∧ y ∉ S ∧ (x, y) ∈ H := by
  obtain ⟨p', rfl⟩ := exists_cons_of_vwalkBet h
  exact exists_crossing_edge_of_vwalk_cons h.1 ha
    ⟨b, List.mem_of_getLast? h.2.2.2, hb⟩

/-- One step preserves `invar_goes_through_current`
(`invar_goes_through_active_holds_upd1`, `BFS_2.thy:738`, where the source
says "active" in the lemma name and "current" everywhere else).

Look at an edge of the walk that first leaves the new discovered set.  Its
source can't be an old vertex: the old invariant applied to that single
edge would put the source in the old frontier, and then the step would have
discovered the target.  The source is therefore in the new frontier, and
it lies on the walk.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_goes_through_active_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_goes_through_current_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (_hS : C.invar_subsets β)
    (hG : C.invar_goes_through_current β) :
    C.invar_goes_through_current (C.step β) := by
  intro u hu v hv p hp
  obtain ⟨x, hx, y, -, hxS, hyS, hedge⟩ :=
    exists_crossing_edge_of_vwalkBet hp hu hv
  apply Set.Nonempty.ne_empty
  by_cases hxcur : x ∈ C.tSet (C.step β).current
  · exact ⟨x, hx, hxcur⟩
  · exfalso
    have hxold : x ∈ C.discovered β :=
      (C.mem_discovered_step h hxS).resolve_right hxcur
    have hyold : y ∉ C.discovered β :=
      fun hy => hyS (C.discovered_subset_discovered_step h hy)
    have hcross := hG x hxold y hyold [x, y] (vwalkBet_edge hedge)
    obtain ⟨z, hzmem, hzcur⟩ := Set.nonempty_iff_ne_empty.2 hcross
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hzmem
    rcases hzmem with rfl | rfl
    · exact hyS (Or.inr (C.mem_step_current h hzcur hedge hyold))
    · exact hyold (Or.inr hzcur)

/-- One step preserves `invar_current_no_out`
(`invar_current_no_out_holds_upd1`, `BFS_2.thy:997`).  In fact the old
invariant isn't needed: the old DAG's vertices were all discovered, and a
new edge starts in the old frontier, while a new frontier vertex wasn't
discovered at all.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_no_out_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_current_no_out_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (_hN : C.invar_current_no_out β) :
    C.invar_current_no_out (C.step β) := by
  intro u hu v he
  have huold := C.not_discovered_of_mem_step_current h hu
  rw [C.step_dag h] at he
  rcases he with he | ⟨hucur, -, -⟩
  · exact huold (hS.2.2.2.1 ⟨v, Or.inl he⟩)
  · exact huold (Or.inr hucur)


/-- A walk is a singleton, or it has a displayed last edge. -/
private theorem vwalkBet_singleton_or_append_edge {H : DGraph V} {a b : V}
    {p : List V} (h : VWalkBet H a p b) :
    (p = [b] ∧ a = b) ∨ ∃ p₁ x, p = p₁ ++ [x, b] ∧
      VWalkBet H a (p₁ ++ [x]) x ∧ (x, b) ∈ H := by
  obtain ⟨p₁, rfl⟩ := exists_append_singleton_of_vwalkBet h
  cases p₁ with
  | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      have hhead := h.2.2.1
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      exact hhead.symm
  | cons c p₁ =>
      have hne : c :: p₁ ≠ [] := by simp
      obtain ⟨p₂, x, hx⟩ : ∃ p₂ x, c :: p₁ = p₂ ++ [x] :=
        ⟨(c :: p₁).dropLast, (c :: p₁).getLast hne,
          (List.dropLast_append_getLast hne).symm⟩
      have hshape : (c :: p₁) ++ [b] = p₂ ++ [x, b] := by rw [hx]; simp
      rw [hshape] at h
      exact Or.inr ⟨p₂, x, hshape, vwalkBet_prefix h,
        (vwalk_cons_cons_iff.1 (vwalkBet_suffix h).1).1⟩

private theorem vwalkBet_append_edge {H : DGraph V} {a x b : V} {p₁ : List V}
    (h : VWalkBet H a (p₁ ++ [x]) x) (he : (x, b) ∈ H) :
    VWalkBet H a (p₁ ++ [x, b]) b := by
  refine ⟨vwalk_append h.1
    (VWalk.cons he (VWalk.single (dVs_right_of_edge he))), by simp, ?_, by simp⟩
  have hhead : (p₁ ++ [x, b]).head? = (p₁ ++ [x]).head? := by
    cases p₁ <;> simp
  rw [hhead]
  exact h.2.2.1

/-- One step preserves `invar_parents_shortest_paths`
(`invar_parents_shortest_paths_holds_upd1`, `BFS_2.thy:1032`).

The induction on the walk's length carries one extra fact: a walk in the
new DAG whose endpoint isn't in the new frontier is a singleton or was
already a walk in the old DAG.  Peeling off the last edge is what makes
that work.  A new last edge ends in the new frontier, and
`dist_current_plus_1_new` says it raises the distance by one, matching the
extra edge.  An old last edge starts at an old DAG vertex, hence outside
the new frontier, so the prefix was a singleton or an old walk and the
whole walk is old either way; the old invariant then applies to it.  The
singleton case matters because a source needn't be a vertex of the old DAG
at all.  This route needs neither the call condition nor
`invar_current_no_out`, which keep Isabelle's places in the hypotheses.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_parents_shortest_paths_holds_upd1`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_parents_shortest_paths_step (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (_hN : C.invar_current_no_out β) (hB : C.invar_dist_bounded β)
    (hP : C.invar_parents_shortest_paths β) :
    C.invar_parents_shortest_paths (C.step β) := by
  intro s hs
  have key : ∀ n, ∀ {p : List V} {v : V}, p.length ≤ n →
      VWalkBet (C.dag (C.step β)) s p v →
      ((p.length - 1 : ℕ) : ℕ∞) = C.dist v ∧
        (v ∉ C.tSet (C.step β).current → p.length = 1 ∨
          VWalkBet (C.dag β) s p v) := by
    intro n
    induction n with
    | zero =>
        intro p v hlen hp
        exact absurd (List.length_eq_zero_iff.1 (by omega)) hp.2.1
    | succ n ih =>
        intro p v hlen hp
        rcases vwalkBet_singleton_or_append_edge hp with
          ⟨rfl, rfl⟩ | ⟨p₁, x, rfl, hpre, hedge⟩
        · have h0 : C.dist s = 0 :=
            distanceSet_eq_zero_iff.2 ⟨hs, C.srcs_subset hs⟩
          exact ⟨by simp [h0], fun _ => Or.inl rfl⟩
        · have hlen' : (p₁ ++ [x]).length ≤ n := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          obtain ⟨hpreShort, hpreOld⟩ := ih hlen' hpre
          rw [C.step_dag h] at hedge
          rcases hedge with hold | ⟨hxcur, hedge, hvold⟩
          · have hxnot : x ∉ C.tSet (C.step β).current := fun hx =>
              C.not_discovered_of_mem_step_current h hx
                (hS.2.2.2.1 ⟨v, Or.inl hold⟩)
            have hfull : VWalkBet (C.dag β) s (p₁ ++ [x, v]) v := by
              rcases hpreOld hxnot with hlen1 | hpreOld
              · have hp₁ : p₁ = [] := by
                  simp only [List.length_append, List.length_cons,
                    List.length_nil] at hlen1
                  exact List.length_eq_zero_iff.1 (by omega)
                subst hp₁
                have hhead := hpre.2.2.1
                simp only [List.nil_append, List.head?_cons, Option.some.injEq]
                  at hhead
                subst hhead
                simpa using vwalkBet_edge hold
              · exact vwalkBet_append_edge hpreOld hold
            exact ⟨hP s hs _ _ hfull, fun _ => Or.inr hfull⟩
          · have hvcur : v ∈ C.tSet (C.step β).current :=
              C.mem_step_current h hxcur hedge hvold
            have hvdist : C.dist v = C.dist x + 1 :=
              C.dist_current_plus_1_new h hS hB hedge hxcur hvcur
            refine ⟨?_, fun hv => absurd hvcur hv⟩
            rw [hvdist, ← hpreShort]
            simp only [List.length_append, List.length_cons, List.length_nil]
            norm_cast
  intro p v hp
  exact (key p.length le_rfl hp).1

/-! ### Termination

A step whose next frontier is nonempty discovers at least one new vertex of
the graph, so the undiscovered count drops; a step whose next frontier is
empty leaves that count alone and drops the frontier's size to zero.  The
fuel bound below uses the first half of the dichotomy, and it needs only
well-formedness and the subset invariant; `bfsMeasure_step_lt` then
spends both halves to drop the measure itself, which gives computation
induction. -/

private theorem bfsFuel_current_empty {β : BFSState AdjMap VSet}
    (h : C.invar_well_formed β) (hS : C.invar_subsets β) {n : ℕ}
    (hn : (dVs C.graph \ C.discovered β).ncard + 1 ≤ n) :
    (C.bfsFuel n β).current = C.P.vset.empty := by
  induction n generalizing β with
  | zero => omega
  | succ n ih =>
      by_cases hcur : β.current ≠ C.P.vset.empty
      · have h' := C.invar_well_formed_step h
        have hS' := C.invar_subsets_step h hS
        have hstep : C.bfsFuel (n + 1) β = C.bfsFuel n (C.step β) := by
          simp [BFSData.bfsFuel, hcur]
        rw [hstep]
        by_cases hnext : C.tSet (C.step β).current = ∅
        · have hempty : (C.step β).current = C.P.vset.empty :=
            (C.tSet_eq_empty_iff h'.2.1).1 hnext
          rw [C.bfsFuel_of_current_empty hempty]
          exact hempty
        · apply ih h' hS'
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hnext
          have hlt : (dVs C.graph \ C.discovered (C.step β)).ncard <
              (dVs C.graph \ C.discovered β).ncard := by
            apply Set.ncard_lt_ncard _ (C.finite_dVs_graph.subset Set.sdiff_subset)
            constructor
            · intro y hy
              refine ⟨hy.1, fun hydis => hy.2 ?_⟩
              rw [C.discovered_step h]
              exact Or.inl hydis
            · intro hsub
              have hx' : x ∈ dVs C.graph \ C.discovered β :=
                ⟨hS'.2.2.1 hx, C.not_discovered_of_mem_step_current h hx⟩
              exact (hsub hx').2 (Or.inr hx)
          omega
      · have hempty : β.current = C.P.vset.empty := of_not_not hcur
        rw [C.bfsFuel_of_current_empty hempty]
        exact hempty

/-- The fueled run reaches an empty frontier, under well-formedness and
the subset invariant alone. -/
theorem bfs_current_empty (h : C.invar_well_formed β) (hS : C.invar_subsets β) :
    (C.bfs β).current = C.P.vset.empty := by
  apply C.bfsFuel_current_empty h hS
  unfold BFSData.bfsMeasure
  omega


/-- A call step drops the measure that sizes the fuel.  When the step
discovers a vertex the undiscovered count drops, and the frontier flag
can contribute at most the one unit that count gives back; when it
discovers none, that count is unchanged and the flag goes from one to
zero.  Well-formedness and the subset invariant are all this needs. -/
theorem bfsMeasure_step_lt (hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β) (hS : C.invar_subsets β) :
    C.bfsMeasure (C.step β) < C.bfsMeasure β := by
  unfold BFSData.bfsMeasure
  rw [ite_eq_right hcall]
  by_cases hnext : C.tSet (C.step β).current = ∅
  · have hempty : (C.step β).current = C.P.vset.empty :=
      (C.tSet_eq_empty_iff (C.invar_well_formed_step h).2.1).1 hnext
    have hdisc : C.discovered (C.step β) = C.discovered β := by
      rw [C.discovered_step h, hnext, Set.union_empty]
    rw [hdisc, ite_eq_left hempty]
    omega
  · have hlt : (dVs C.graph \ C.discovered (C.step β)).ncard <
        (dVs C.graph \ C.discovered β).ncard := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hnext
      have hS' := C.invar_subsets_step h hS
      apply Set.ncard_lt_ncard _ (C.finite_dVs_graph.subset Set.sdiff_subset)
      constructor
      · intro y hy
        exact ⟨hy.1, fun hydis => hy.2
          (C.discovered_subset_discovered_step h hydis)⟩
      · intro hsub
        have hx' : x ∈ dVs C.graph \ C.discovered β :=
          ⟨hS'.2.2.1 hx, C.not_discovered_of_mem_step_current h hx⟩
        exact (hsub hx').2 (Or.inr hx)
    have hflag : (if (C.step β).current = C.P.vset.empty then 0 else 1) ≤ 1 := by
      split <;> omega
    omega

/-- From a well-formed state satisfying the subset invariant, any fueled
run that reaches an empty frontier is the top-level run.  This is the
form executable runs use: a program supplies its own computable fuel
bound, and fuel stability identifies a finished run with `bfs`. -/
theorem bfs_eq_bfsFuel_of_current_empty (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) {n : ℕ}
    (hn : (C.bfsFuel n β).current = C.P.vset.empty) :
    C.bfs β = C.bfsFuel n β :=
  C.bfsFuel_eq_of_current_empty (C.bfs_current_empty h hS) hn

/-- Computation induction from well-formedness and the subset invariant:
the step receives an induction hypothesis for the recursive call when
the call condition allows it, and it may assume both invariants at
every state it sees.  The proof is strong induction on `bfsMeasure`. -/
theorem bfsInduct_of_well_formed_subsets {P : BFSState AdjMap VSet → Prop}
    {β : BFSState AdjMap VSet} (h : C.invar_well_formed β)
    (hS : C.invar_subsets β)
    (step : ∀ β, C.invar_well_formed β → C.invar_subsets β →
      (C.BFS_call_1_conds β → P (C.step β)) → P β) : P β := by
  have key : ∀ n β, C.bfsMeasure β = n → C.invar_well_formed β →
      C.invar_subsets β → P β := by
    intro n
    refine Nat.strong_induction_on n fun n ih β hβ h hS => ?_
    exact step β h hS fun hcall =>
      ih _ (by rw [← hβ]; exact C.bfsMeasure_step_lt hcall h hS) _ rfl
        (C.invar_well_formed_step h) (C.invar_subsets_step h hS)
  exact key _ β rfl h hS

/-- The top-level recursive equation, under well-formedness and the subset
invariant. -/
theorem bfs_call (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (hcall : C.BFS_call_1_conds β) : C.bfs β = C.bfs (C.step β) := by
  have hstep : C.bfsFuel ((C.bfsMeasure (C.step β) + 1) + 1) β =
      C.bfsFuel (C.bfsMeasure (C.step β) + 1) (C.step β) := by
    simp [BFSData.bfsFuel, hcall]
  rw [C.bfs_eq_bfsFuel_of_current_empty h hS
      (n := (C.bfsMeasure (C.step β) + 1) + 1)
      (by rw [hstep]
          exact C.bfs_current_empty (C.invar_well_formed_step h)
            (C.invar_subsets_step h hS)),
    hstep]
  rfl

/-- The top-level return equation, which needs no hypothesis at all. -/
theorem bfs_ret (hret : C.BFS_ret_1_conds β) : C.bfs β = β :=
  C.bfsFuel_of_current_empty hret _

/-- Both top-level unfolding equations on the proved class
(`BFS_simps`, with well-formedness and subsets in place of a domain
hypothesis).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_simps`)][abdulaziz2025graphtraversalafp]. -/
theorem bfs_simps (h : C.invar_well_formed β) (hS : C.invar_subsets β) :
    (C.BFS_call_1_conds β → C.bfs β = C.bfs (C.step β)) ∧
      (C.BFS_ret_1_conds β → C.bfs β = β) :=
  ⟨C.bfs_call h hS, fun hret => C.bfs_ret hret⟩


/-! ### Whole-run invariants

Each whole-run theorem comes in two forms: `..._bfsFuel` for any
amount of fuel, where no termination hypothesis is needed because a
run that stops early has still only taken call steps, and `..._bfs` for
the top-level measure-fueled function.  The proofs all go through
`bfsFuel_preserves`, applied to a conjunction of invariants that a step
preserves.  Where Isabelle has the whole-run theorem, its invariant
hypotheses keep the source's order, and the docstring names it.

Isabelle carries seven invariants together in the hypotheses of
`invar_dist_holds` and `invar_parents_shortest_paths_holds`, without
giving the five middle ones whole-run lemmas of their own.  The
`invar_core` theorems below state that seven-invariant conjunction
outright, since those later theorems consume it.  The five middle
invariants also get individual names, and their hypotheses say what
their own preservation closes over rather than copying the core.
`invar_3_1`, `invar_3_2`, and `invar_dist_bounded` genuinely travel with
each other, well-formedness, and `invar_current_reachable`, because each
step proof reads the old distance levels; neither the subset invariant
nor `invar_3_3` belongs to that bundle.  `invar_3_3` and
`invar_current_reachable` need only well-formedness beside themselves. -/

private abbrev invar_core (β : BFSState AdjMap VSet) : Prop :=
  C.invar_well_formed β ∧ C.invar_subsets β ∧ C.invar_3_1 β ∧
    C.invar_3_2 β ∧ C.invar_3_3 β ∧ C.invar_dist_bounded β ∧
    C.invar_current_reachable β

private theorem invar_core_step {β : BFSState AdjMap VSet}
    (hcall : C.BFS_call_1_conds β) (h : C.invar_core β) :
    C.invar_core (C.step β) := by
  obtain ⟨h, hS, h31, h32, h33, hB, hR⟩ := h
  exact ⟨C.invar_well_formed_step h, C.invar_subsets_step h hS,
    C.invar_3_1_step hcall h hS h31 h32 hB hR,
    C.invar_3_2_step hcall h hS h31 h32 hB hR,
    C.invar_3_3_step hcall h hS h33,
    C.invar_dist_bounded_step hcall h hS h31 h32 h33 hB hR,
    C.invar_current_reachable_step hcall h hS hR⟩

/-- The distance-level invariants that `invar_3_1`, `invar_3_2`, and
`invar_dist_bounded` close over.  This is deliberately smaller than
`invar_core`: the subset invariant and `invar_3_3` aren't in it. -/
private abbrev invar_levels (β : BFSState AdjMap VSet) : Prop :=
  C.invar_well_formed β ∧ C.invar_3_1 β ∧ C.invar_3_2 β ∧
    C.invar_dist_bounded β ∧ C.invar_current_reachable β

private theorem invar_levels_step {β : BFSState AdjMap VSet}
    (_hcall : C.BFS_call_1_conds β) (h : C.invar_levels β) :
    C.invar_levels (C.step β) := by
  obtain ⟨h, h31, h32, hB, hR⟩ := h
  exact ⟨C.invar_well_formed_step h, C.invar_3_1_step' h h31 h32 hB hR,
    C.invar_3_2_step' h h31 h32 hB hR,
    C.invar_dist_bounded_step' h h31 h32 hB hR,
    C.invar_current_reachable_step' h hR⟩

private theorem invar_3_3_bundle_step {β : BFSState AdjMap VSet}
    (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β ∧ C.invar_3_3 β) :
    C.invar_well_formed (C.step β) ∧ C.invar_3_3 (C.step β) :=
  ⟨C.invar_well_formed_step h.1, C.invar_3_3_step' h.1 h.2⟩

private theorem invar_current_reachable_bundle_step {β : BFSState AdjMap VSet}
    (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β ∧ C.invar_current_reachable β) :
    C.invar_well_formed (C.step β) ∧ C.invar_current_reachable (C.step β) :=
  ⟨C.invar_well_formed_step h.1, C.invar_current_reachable_step' h.1 h.2⟩

private theorem invar_subsets_bundle_step {β : BFSState AdjMap VSet}
    (_hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β ∧ C.invar_subsets β) :
    C.invar_well_formed (C.step β) ∧ C.invar_subsets (C.step β) :=
  ⟨C.invar_well_formed_step h.1, C.invar_subsets_step h.1 h.2⟩

private theorem invar_goes_through_current_bundle_step {β : BFSState AdjMap VSet}
    (hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β ∧ C.invar_subsets β ∧
      C.invar_goes_through_current β) :
    C.invar_well_formed (C.step β) ∧ C.invar_subsets (C.step β) ∧
      C.invar_goes_through_current (C.step β) :=
  ⟨C.invar_well_formed_step h.1, C.invar_subsets_step h.1 h.2.1,
    C.invar_goes_through_current_step hcall h.1 h.2.1 h.2.2⟩

private theorem invar_current_no_out_bundle_step {β : BFSState AdjMap VSet}
    (hcall : C.BFS_call_1_conds β)
    (h : C.invar_well_formed β ∧ C.invar_subsets β ∧
      C.invar_current_no_out β) :
    C.invar_well_formed (C.step β) ∧ C.invar_subsets (C.step β) ∧
      C.invar_current_no_out (C.step β) :=
  ⟨C.invar_well_formed_step h.1, C.invar_subsets_step h.1 h.2.1,
    C.invar_current_no_out_step hcall h.1 h.2.1 h.2.2⟩

private theorem invar_dist_bundle_step {β : BFSState AdjMap VSet}
    (hcall : C.BFS_call_1_conds β) (h : C.invar_core β ∧ C.invar_dist β) :
    C.invar_core (C.step β) ∧ C.invar_dist (C.step β) :=
  ⟨C.invar_core_step hcall h.1,
    C.invar_dist_step hcall h.1.1 h.1.2.1 h.1.2.2.2.2.2.1 h.2⟩

private theorem invar_parents_shortest_paths_bundle_step
    {β : BFSState AdjMap VSet} (hcall : C.BFS_call_1_conds β)
    (h : C.invar_core β ∧ C.invar_current_no_out β ∧
      C.invar_parents_shortest_paths β) :
    C.invar_core (C.step β) ∧ C.invar_current_no_out (C.step β) ∧
      C.invar_parents_shortest_paths (C.step β) :=
  ⟨C.invar_core_step hcall h.1,
    C.invar_current_no_out_step hcall h.1.1 h.1.2.1 h.2.1,
    C.invar_parents_shortest_paths_step hcall h.1.1 h.1.2.1 h.2.1
      h.1.2.2.2.2.2.1 h.2.2⟩

/-- The seven invariants in Isabelle's core bundle survive any fueled run.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_holds` and `invar_parents_shortest_paths_holds`)][abdulaziz2025graphtraversalafp];
those theorems carry the bundle in their hypotheses; the fueled conjunction is stated here. -/
theorem invar_core_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (h33 : C.invar_3_3 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_well_formed (C.bfsFuel n β) ∧ C.invar_subsets (C.bfsFuel n β) ∧
      C.invar_3_1 (C.bfsFuel n β) ∧ C.invar_3_2 (C.bfsFuel n β) ∧
      C.invar_3_3 (C.bfsFuel n β) ∧ C.invar_dist_bounded (C.bfsFuel n β) ∧
      C.invar_current_reachable (C.bfsFuel n β) :=
  C.bfsFuel_preserves (fun _ => C.invar_core_step) ⟨h, hS, h31, h32, h33, hB, hR⟩ n

/-- The seven invariants in Isabelle's core bundle survive the top-level run.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_holds` and `invar_parents_shortest_paths_holds`)][abdulaziz2025graphtraversalafp];
those theorems carry the bundle in their hypotheses; the conjunction is stated here. -/
theorem invar_core_bfs (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β) (h33 : C.invar_3_3 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) :
    C.invar_well_formed (C.bfs β) ∧ C.invar_subsets (C.bfs β) ∧
      C.invar_3_1 (C.bfs β) ∧ C.invar_3_2 (C.bfs β) ∧
      C.invar_3_3 (C.bfs β) ∧ C.invar_dist_bounded (C.bfs β) ∧
      C.invar_current_reachable (C.bfs β) :=
  C.invar_core_bfsFuel h hS h31 h32 h33 hB hR _

/-- Well-formedness survives any fueled run (`invar_well_formed_holds`,
`BFS_2.thy:285`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_well_formed_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_well_formed_bfsFuel (h : C.invar_well_formed β) (n : ℕ) :
    C.invar_well_formed (C.bfsFuel n β) :=
  C.bfsFuel_preserves (fun _ _ h => C.invar_well_formed_step h) h n

theorem invar_well_formed_bfs (h : C.invar_well_formed β) :
    C.invar_well_formed (C.bfs β) :=
  C.invar_well_formed_bfsFuel h _

/-- The subset invariant survives any fueled run (`invar_subsets_holds`,
`BFS_2.thy:326`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_subsets_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_subsets_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (n : ℕ) : C.invar_subsets (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_subsets_bundle_step) ⟨h, hS⟩ n).2

theorem invar_subsets_bfs (h : C.invar_well_formed β) (hS : C.invar_subsets β) :
    C.invar_subsets (C.bfs β) :=
  C.invar_subsets_bfsFuel h hS _
/-- `invar_3_1` survives any fueled run.  Isabelle has no individual
whole-run lemma for it, so the hypotheses are the distance-level bundle
that its step proof actually needs: well-formedness, `invar_3_1`,
`invar_3_2`, `invar_dist_bounded`, and `invar_current_reachable`.  The
subset invariant and `invar_3_3` from `invar_core` aren't assumed.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_1_holds_upd1_new`)][abdulaziz2025graphtraversalafp]; the individual whole-run form is
derived here. -/
theorem invar_3_1_bfsFuel (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_3_1 (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_levels_step) ⟨h, h31, h32, hB, hR⟩ n).2.1

theorem invar_3_1_bfs (h : C.invar_well_formed β) (h31 : C.invar_3_1 β)
    (h32 : C.invar_3_2 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) : C.invar_3_1 (C.bfs β) :=
  C.invar_3_1_bfsFuel h h31 h32 hB hR _

/-- `invar_3_2` survives any fueled run, again under the distance-level
bundle rather than the whole core.  Its step proof uses the new
`invar_3_1`, which is why it can't travel alone.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_2_holds_upd1_new`)][abdulaziz2025graphtraversalafp]; the individual whole-run form is
derived here. -/
theorem invar_3_2_bfsFuel (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_3_2 (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_levels_step)
    ⟨h, h31, h32, hB, hR⟩ n).2.2.1

theorem invar_3_2_bfs (h : C.invar_well_formed β) (h31 : C.invar_3_1 β)
    (h32 : C.invar_3_2 β) (hB : C.invar_dist_bounded β)
    (hR : C.invar_current_reachable β) : C.invar_3_2 (C.bfs β) :=
  C.invar_3_2_bfsFuel h h31 h32 hB hR _

/-- `invar_3_3` survives any fueled run from well-formedness and itself.
It doesn't need the distance levels, the subset invariant, or the rest
of the core.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_3_3_holds_upd1`)][abdulaziz2025graphtraversalafp]; the individual whole-run form is
derived here. -/
theorem invar_3_3_bfsFuel (h : C.invar_well_formed β) (h33 : C.invar_3_3 β)
    (n : ℕ) : C.invar_3_3 (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_3_3_bundle_step) ⟨h, h33⟩ n).2

theorem invar_3_3_bfs (h : C.invar_well_formed β) (h33 : C.invar_3_3 β) :
    C.invar_3_3 (C.bfs β) :=
  C.invar_3_3_bfsFuel h h33 _

/-- `invar_current_reachable` survives any fueled run from
well-formedness and itself.  The distance-level theorems above carry it
because they need finite frontier distances, but preserving finiteness
doesn't need them back.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_reachable_holds_upd1`)][abdulaziz2025graphtraversalafp]; the individual whole-run
form is derived here. -/
theorem invar_current_reachable_bfsFuel (h : C.invar_well_formed β)
    (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_current_reachable (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_current_reachable_bundle_step)
    ⟨h, hR⟩ n).2

theorem invar_current_reachable_bfs (h : C.invar_well_formed β)
    (hR : C.invar_current_reachable β) :
    C.invar_current_reachable (C.bfs β) :=
  C.invar_current_reachable_bfsFuel h hR _

/-- `invar_dist_bounded` survives any fueled run under the
distance-level bundle.  In particular it doesn't assume `invar_3_3`,
even though Isabelle's one-step lemma carries that hypothesis, and it
doesn't assume the subset invariant either.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_bounded_holds_upd1`)][abdulaziz2025graphtraversalafp]; the individual whole-run form
is derived here. -/
theorem invar_dist_bounded_bfsFuel (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_dist_bounded (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_levels_step)
    ⟨h, h31, h32, hB, hR⟩ n).2.2.2.1

theorem invar_dist_bounded_bfs (h : C.invar_well_formed β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β) :
    C.invar_dist_bounded (C.bfs β) :=
  C.invar_dist_bounded_bfsFuel h h31 h32 hB hR _

/-- `invar_goes_through_current` survives any fueled run
(`invar_goes_through_current_holds`, `BFS_2.thy:813`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_goes_through_current_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_goes_through_current_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hG : C.invar_goes_through_current β) (n : ℕ) :
    C.invar_goes_through_current (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_goes_through_current_bundle_step)
    ⟨h, hS, hG⟩ n).2.2

theorem invar_goes_through_current_bfs (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hG : C.invar_goes_through_current β) :
    C.invar_goes_through_current (C.bfs β) :=
  C.invar_goes_through_current_bfsFuel h hS hG _

/-- `invar_dist` survives any fueled run (`invar_dist_holds`,
`BFS_2.thy:969`), with the core invariants carried in Isabelle's order.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_dist_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_dist_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β)
    (h33 : C.invar_3_3 β) (hB : C.invar_dist_bounded β) (hD : C.invar_dist β)
    (hR : C.invar_current_reachable β) (n : ℕ) :
    C.invar_dist (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_dist_bundle_step)
    ⟨⟨h, hS, h31, h32, h33, hB, hR⟩, hD⟩ n).2

theorem invar_dist_bfs (h : C.invar_well_formed β) (hS : C.invar_subsets β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β) (h33 : C.invar_3_3 β)
    (hB : C.invar_dist_bounded β) (hD : C.invar_dist β)
    (hR : C.invar_current_reachable β) : C.invar_dist (C.bfs β) :=
  C.invar_dist_bfsFuel h hS h31 h32 h33 hB hD hR _

/-- `invar_current_no_out` survives any fueled run
(`invar_current_no_out_holds`, `BFS_2.thy:1008`).

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_current_no_out_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_current_no_out_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hN : C.invar_current_no_out β) (n : ℕ) :
    C.invar_current_no_out (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_current_no_out_bundle_step)
    ⟨h, hS, hN⟩ n).2.2

theorem invar_current_no_out_bfs (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hN : C.invar_current_no_out β) :
    C.invar_current_no_out (C.bfs β) :=
  C.invar_current_no_out_bfsFuel h hS hN _

/-- `invar_parents_shortest_paths` survives any fueled run
(`invar_parents_shortest_paths_holds`, `BFS_2.thy:1219`), with the
auxiliary invariants in Isabelle's order.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`invar_parents_shortest_paths_holds`)][abdulaziz2025graphtraversalafp]. -/
theorem invar_parents_shortest_paths_bfsFuel (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hN : C.invar_current_no_out β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β) (h33 : C.invar_3_3 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β)
    (hP : C.invar_parents_shortest_paths β) (n : ℕ) :
    C.invar_parents_shortest_paths (C.bfsFuel n β) :=
  (C.bfsFuel_preserves (fun _ => C.invar_parents_shortest_paths_bundle_step)
    ⟨⟨h, hS, h31, h32, h33, hB, hR⟩, hN, hP⟩ n).2.2

theorem invar_parents_shortest_paths_bfs (h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hN : C.invar_current_no_out β)
    (h31 : C.invar_3_1 β) (h32 : C.invar_3_2 β) (h33 : C.invar_3_3 β)
    (hB : C.invar_dist_bounded β) (hR : C.invar_current_reachable β)
    (hP : C.invar_parents_shortest_paths β) :
    C.invar_parents_shortest_paths (C.bfs β) :=
  C.invar_parents_shortest_paths_bfsFuel h hS hN h31 h32 h33 hB hR hP _

/-! ### Correctness at a return state

Isabelle separates the last step of each final theorem from the run that
reaches it.  The three lemmas here keep that separation and Isabelle's
hypotheses in the source's order: they speak about an arbitrary state
satisfying the return condition and the named invariants, with no claim
that a particular run produced it.  Those aren't the trivial
invariant-preservation lemmas for a return step, which the identity
return equation already covers; they're the correctness content that
the whole-run invariants get fed into. -/

/-- At a return state, a vertex outside the visited set has no walk from
a source (`BFS_correct_1_ret_1`, `BFS_2.thy:1249`).  Such a walk would
have to cross the frontier by `invar_goes_through_current`, and the
return condition says that frontier is empty.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1_ret_1`)][abdulaziz2025graphtraversalafp]. -/
theorem BFS_correct_1_ret_1 (hS : C.invar_subsets β)
    (hG : C.invar_goes_through_current β) (hret : C.BFS_ret_1_conds β)
    (hu : u ∈ C.sources) {t : V} (ht : t ∉ C.tSet β.visited) :
    ¬ ∃ p, VWalkBet C.graph u p t := by
  rintro ⟨p, hp⟩
  have hcur : C.tSet β.current = ∅ := by
    rw [hret]
    exact C.P.vset.set_empty
  have ht' : t ∉ C.discovered β := by
    rintro (h | h)
    · exact ht h
    · rw [hcur] at h
      exact h
  have hcross := hG u (hS.2.2.2.2 hu) t ht' p hp
  rw [hcur, Set.inter_empty] at hcross
  exact hcross rfl

/-- At a return state, a visited non-source has the same distance from
the sources in the parents DAG as in the graph (`BFS_correct_2_ret_1`,
`BFS_2.thy:1255`).  Well-formedness and the return condition keep
Isabelle's places, although `invar_dist` already applies to every
discovered non-source, visited ones included.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_2_ret_1`)][abdulaziz2025graphtraversalafp]. -/
theorem BFS_correct_2_ret_1 (_h : C.invar_well_formed β)
    (hS : C.invar_subsets β) (hD : C.invar_dist β)
    (_hret : C.BFS_ret_1_conds β) {t : V}
    (ht : t ∈ C.tSet β.visited \ C.sources) :
    distanceSet C.graph C.sources t = distanceSet (C.dag β) C.sources t :=
  hD t ⟨hS.2.1 ht.1, ht.2⟩ (Or.inl ht.1)

/-- At a return state, every parents-DAG walk from a source attains the
graph distance of its endpoint (`BFS_correct_3_ret_1`,
`BFS_2.thy:1263`).  Here too the return condition is Isabelle's
packaging rather than mathematical content, since the invariant itself
says this at every state where it holds.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_3_ret_1`)][abdulaziz2025graphtraversalafp]. -/
theorem BFS_correct_3_ret_1 (hP : C.invar_parents_shortest_paths β)
    (_hret : C.BFS_ret_1_conds β) (hu : u ∈ C.sources) {p : List V}
    (hp : VWalkBet (C.dag β) u p v) :
    ((p.length - 1 : ℕ) : ℕ∞) = distanceSet C.graph C.sources v :=
  hP u hu p v hp

/-! ### The distance-level characterization

The invariant proofs above cover an arbitrary state.  For the initial run
the file also keeps a sharper description: the next theorem says outright
what the `k`-th iterate from the initial state is: the frontier is distance
level `k`, the visited set is the levels below it, and the DAG holds exactly
the graph edges whose source has finite source distance, whose
destination is one farther away, and whose destination distance is at
most `k`.  In the formal set the last condition, `C.dist e.2 ≤ k`,
already forces both distances to be finite; without it, an edge between
unreachable vertices would slip in through `⊤ = ⊤ + 1`, even though the
search never records it as a parent edge.  One induction on `k` proves
all three at once, with `distanceSet_parent` supplying the predecessor
that discovers each vertex of the next level.  Note that plain iteration
applies `step` even to an empty frontier; that's harmless, since an
empty level means every higher level is empty too, and it's what lets
the statement cover every `k`. -/

private theorem enat_nat_succ (k : ℕ) : (((k + 1 : ℕ)) : ℕ∞) = (k : ℕ∞) + 1 := by
  norm_cast

private theorem enat_le_iff_lt_succ {a : ℕ∞} {k : ℕ} :
    a ≤ k ↔ a < (((k + 1 : ℕ)) : ℕ∞) := by
  rw [enat_nat_succ, ENat.lt_add_one_iff (by simp)]

private theorem enat_eq_succ_of_le_of_not_le {a : ℕ∞} {k : ℕ}
    (h : a ≤ (((k + 1 : ℕ)) : ℕ∞)) (h₂ : ¬ a ≤ k) : a = (((k + 1 : ℕ)) : ℕ∞) := by
  rw [enat_nat_succ] at h ⊢
  exact le_antisymm h ((ENat.add_one_le_iff (by simp)).2 (lt_of_not_ge h₂))

private theorem enat_cancel_add_one {a : ℕ∞} {k : ℕ} (h : a + 1 = (k : ℕ∞) + 1) :
    a = k :=
  le_antisymm ((ENat.add_le_add_iff_right (by simp)).1 h.le)
    ((ENat.add_le_add_iff_right (by simp)).1 h.ge)

/-- After `k` iterations from the initial state, the frontier is the set of
vertices at source distance `k`, the visited set is those below `k`, and
the DAG is exactly the graph edges `e` with
`C.dist e.2 = C.dist e.1 + 1` and `C.dist e.2 ≤ k`.  The bound on the
destination is essential: together with the equation it makes the
source distance (and the destination distance) finite, so an edge
between unreachable vertices, where `⊤ = ⊤ + 1`, isn't a parent edge.
The state is also well-formed.  Empty sources need no separate case;
all three sets in the characterization are then empty. -/
theorem iterate_initialState (k : ℕ) :
    C.invar_well_formed ((C.step)^[k] C.initialState) ∧
    C.tSet ((C.step)^[k] C.initialState).visited = {v | C.dist v < k} ∧
    C.tSet ((C.step)^[k] C.initialState).current = {v | C.dist v = k} ∧
    C.dag ((C.step)^[k] C.initialState) =
      {e | e ∈ C.graph ∧ C.dist e.2 = C.dist e.1 + 1 ∧ C.dist e.2 ≤ k} := by
  induction k with
  | zero =>
      refine ⟨⟨C.P.vset.invar_empty, C.srcs_invar, C.graphInv_initialState,
        C.finite_vsets _, C.finite_vsets _⟩, ?_, ?_, ?_⟩
      · change C.tSet C.P.vset.empty = _
        have h₁ : C.tSet C.P.vset.empty = ∅ := C.P.vset.set_empty
        rw [h₁]
        ext x
        simp
      · ext x
        change x ∈ C.sources ↔ C.dist x = 0
        rw [distanceSet_eq_zero_iff]
        exact ⟨fun hx => ⟨hx, C.srcs_subset hx⟩, fun hx => hx.1⟩
      · change C.dag C.initialState = _
        rw [C.dag_initialState]
        ext ⟨a, b⟩
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
        intro _ hdist hle
        rw [hdist] at hle
        simp at hle
  | succ k ih =>
      obtain ⟨hWF, hvis, hcur, hdag⟩ := ih
      rw [Function.iterate_succ_apply']
      have hdis : C.discovered ((C.step)^[k] C.initialState) = {v | C.dist v ≤ k} := by
        ext x
        change x ∈ C.tSet _ ∪ C.tSet _ ↔ _
        rw [hvis, hcur]
        simp only [Set.mem_union, Set.mem_ofPred_eq, le_iff_lt_or_eq]
      -- A neighbour of level `k` that wasn't already discovered is at level `k+1`.
      have key : ∀ {a b : V}, C.dist a = k → (a, b) ∈ C.graph → ¬ C.dist b ≤ k →
          C.dist b = (((k + 1 : ℕ)) : ℕ∞) := by
        intro a b ha hedge hb
        apply enat_eq_succ_of_le_of_not_le _ hb
        have hle : C.dist b ≤ C.dist a + 1 := distanceSet_edge_le hedge
        rw [ha] at hle
        rwa [enat_nat_succ]
      refine ⟨C.invar_well_formed_step hWF, ?_, ?_, ?_⟩
      · rw [C.step_visited hWF, hdis]
        ext x
        simp only [Set.mem_ofPred_eq]
        exact enat_le_iff_lt_succ
      · ext x
        constructor
        · intro hx
          obtain ⟨a, ha, hedge, hxnot⟩ := C.exists_edge_of_mem_step_current hWF hx
          rw [hcur] at ha
          rw [hdis] at hxnot
          exact key ha hedge hxnot
        · intro hx
          have hx' : C.dist x = (((k + 1 : ℕ)) : ℕ∞) := hx
          have h0 : 0 < C.dist x := by rw [hx']; norm_cast; omega
          have hfin : C.dist x ≠ ⊤ := by rw [hx']; simp
          obtain ⟨w, hw₀, hedge⟩ := distanceSet_parent h0 hfin
          have hw : C.dist w + 1 = C.dist x := hw₀
          have hdw : C.dist w = k := by
            apply enat_cancel_add_one
            rw [hw, hx', enat_nat_succ]
          apply C.mem_step_current hWF
          · rw [hcur]
            exact hdw
          · exact hedge
          · rw [hdis]
            simp only [Set.mem_ofPred_eq, hx']
            norm_cast
            omega
      · ext ⟨a, b⟩
        rw [C.step_dag hWF, hdag, hcur, hdis]
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro (⟨he, hdist, hle⟩ | ⟨ha, he, hb⟩)
          · refine ⟨he, hdist, le_trans hle ?_⟩
            norm_cast
            omega
          · have hb' : C.dist b = (((k + 1 : ℕ)) : ℕ∞) := key ha he hb
            refine ⟨he, ?_, hb'.le⟩
            rw [hb', ha, enat_nat_succ]
        · rintro ⟨he, hdist, hle⟩
          by_cases hb : C.dist b ≤ k
          · exact Or.inl ⟨he, hdist, hb⟩
          · have hb' : C.dist b = (((k + 1 : ℕ)) : ℕ∞) :=
              enat_eq_succ_of_le_of_not_le hle hb
            have ha : C.dist a = k := by
              apply enat_cancel_add_one
              rw [← hdist, hb', enat_nat_succ]
            exact Or.inr ⟨ha, he, hb⟩


/-! ### The invariants, from the level characterization

For iterates of the initial state, ten of the eleven invariants read
straight off the level description.  The eleventh, `invar_dist`, instead goes
through `invar_dist_step` by induction on the number of iterations;
the level description supplies the auxiliary
hypotheses that lemma needs at each step.  These `..._iterate` theorems are
the initial run's specialization; the arbitrary-state one-step and whole-run
proofs stand on their own above. -/

/-- If every edge raises a potential by exactly one, a walk raises it by its
edge count. -/
private theorem vwalkBet_add_length {H : DGraph V} {f : V → ℕ∞}
    (hedge : ∀ {a b : V}, (a, b) ∈ H → f b = f a + 1)
    {a b : V} {p : List V} (h : VWalkBet H a p b) :
    f b = f a + ((p.length - 1 : ℕ) : ℕ∞) := by
  have key : ∀ {p : List V} {a b : V}, VWalk H p → p.head? = some a →
      p.getLast? = some b → f b = f a + ((p.length - 1 : ℕ) : ℕ∞) := by
    intro p a b h
    induction h generalizing a b with
    | nil => simp
    | single _ =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton]
        rintro rfl rfl
        simp
    | @cons x y vs he _ ih =>
        intro hhead hlast
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hlast' : (y :: vs).getLast? = some b := by
          have : (x :: y :: vs).getLast? = (y :: vs).getLast? := by
            cases vs <;> simp
          rwa [this] at hlast
        have := ih rfl hlast'
        rw [this, hedge he]
        simp only [List.length_cons]
        rw [add_assoc]
        congr 1
        rw [add_comm (1 : ℕ∞)]
        norm_cast
  exact key h.1 h.2.2.1 h.2.2.2

/-- If every edge raises a potential by at most one, a walk that starts at or
below level `k` and gets above it must pass through level `k`. -/
private theorem exists_eq_mem_of_vwalk_cons {H : DGraph V} {f : V → ℕ∞}
    (hstep : ∀ {a b : V}, (a, b) ∈ H → f b ≤ f a + 1) {k : ℕ} :
    ∀ {p : List V} {u : V}, VWalk H (u :: p) → f u ≤ k →
      (∃ x ∈ u :: p, (k : ℕ∞) < f x) → ∃ x ∈ u :: p, f x = k := by
  intro p
  induction p with
  | nil =>
      intro u _ hu ⟨x, hx, hgt⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact absurd hgt (not_lt.2 hu)
  | cons w p ih =>
      intro u h hu hex
      by_cases huk : f u = k
      · exact ⟨u, by simp, huk⟩
      · have hult : f u < k := lt_of_le_of_ne hu huk
        rw [vwalk_cons_cons_iff] at h
        obtain ⟨x, hx, hxeq⟩ := ih h.2
          (le_trans (hstep h.1) ((ENat.add_one_le_iff' (by simp)).2 hult))
          (by
            obtain ⟨x, hx, hgt⟩ := hex
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact absurd hgt (not_lt.2 hu)
            · exact ⟨x, List.mem_cons.2 hx, hgt⟩)
        exact ⟨x, List.mem_cons_of_mem _ hx, hxeq⟩

theorem discovered_iterate (k : ℕ) :
    C.discovered ((C.step)^[k] C.initialState) = {v | C.dist v ≤ k} := by
  obtain ⟨-, hvis, hcur, -⟩ := C.iterate_initialState k
  ext x
  change x ∈ C.tSet _ ∪ C.tSet _ ↔ _
  rw [hvis, hcur]
  simp only [Set.mem_union, Set.mem_ofPred_eq, le_iff_lt_or_eq]

private theorem mem_dVs_graph_of_dist_ne_top (h : C.dist v ≠ ⊤) : v ∈ dVs C.graph := by
  by_contra hv
  exact h (distanceSet_eq_top_of_not_mem_dVs hv)

theorem invar_well_formed_iterate (k : ℕ) :
    C.invar_well_formed ((C.step)^[k] C.initialState) :=
  (C.iterate_initialState k).1

theorem invar_subsets_iterate (k : ℕ) :
    C.invar_subsets ((C.step)^[k] C.initialState) := by
  obtain ⟨-, hvis, hcur, hdag⟩ := C.iterate_initialState k
  have hdis := C.discovered_iterate k
  refine ⟨fun e he => by rw [hdag] at he; exact he.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hvis] at hx
    exact C.mem_dVs_graph_of_dist_ne_top (enat_ne_top_of_le_nat hx.le)
  · intro x hx
    rw [hcur] at hx
    exact C.mem_dVs_graph_of_dist_ne_top (by rw [hx]; simp)
  · rintro x ⟨y, he | he⟩ <;> rw [hdag] at he <;> rw [hdis]
    · exact le_trans (by simp [he.2.1]) he.2.2
    · exact he.2.2
  · intro x hx
    rw [hdis]
    have h0 : C.dist x = 0 := distanceSet_eq_zero_iff.2 ⟨hx, C.srcs_subset hx⟩
    change C.dist x ≤ k
    rw [h0]
    exact zero_le

theorem invar_3_1_iterate (k : ℕ) :
    C.invar_3_1 ((C.step)^[k] C.initialState) := by
  have hcur := (C.iterate_initialState k).2.2.1
  intro v hv u
  rw [hcur] at hv ⊢
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [hv]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem invar_3_2_iterate (k : ℕ) :
    C.invar_3_2 ((C.step)^[k] C.initialState) := by
  have hcur := (C.iterate_initialState k).2.2.1
  intro v hv u hu
  rw [hcur] at hv
  rw [C.discovered_iterate k] at hu
  exact hv ▸ hu

theorem invar_3_3_iterate (k : ℕ) :
    C.invar_3_3 ((C.step)^[k] C.initialState) := by
  have hvis := (C.iterate_initialState k).2.1
  intro v hv x hedge
  rw [hvis] at hv
  rw [C.discovered_iterate k]
  have hle : C.dist x ≤ C.dist v + 1 := distanceSet_edge_le hedge
  exact le_trans hle ((ENat.add_one_le_iff' (by simp)).2 hv)

theorem invar_current_reachable_iterate (k : ℕ) :
    C.invar_current_reachable ((C.step)^[k] C.initialState) := by
  intro v hv
  rw [C.discovered_iterate k] at hv
  exact lt_of_le_of_lt hv (by simp)

theorem invar_current_no_out_iterate (k : ℕ) :
    C.invar_current_no_out ((C.step)^[k] C.initialState) := by
  obtain ⟨-, -, hcur, hdag⟩ := C.iterate_initialState k
  intro u hu x he
  rw [hcur] at hu
  rw [hdag] at he
  obtain ⟨-, hdist, hle⟩ := he
  rw [hu] at hdist
  rw [hdist] at hle
  have : (k : ℕ∞) + 1 ≤ k := hle
  have hlt : (k : ℕ∞) < k + 1 := ENat.natCast_lt_succ
  exact absurd this (not_le.2 hlt)

theorem invar_dist_bounded_iterate (k : ℕ) :
    C.invar_dist_bounded ((C.step)^[k] C.initialState) := by
  intro v hv u hle
  rw [C.discovered_iterate k] at hv ⊢
  exact le_trans hle hv

theorem invar_goes_through_current_iterate (k : ℕ) :
    C.invar_goes_through_current ((C.step)^[k] C.initialState) := by
  intro u hu v hv p hp
  rw [C.discovered_iterate k] at hu hv
  obtain ⟨p', rfl⟩ := exists_cons_of_vwalkBet hp
  obtain ⟨x, hxmem, hx⟩ := exists_eq_mem_of_vwalk_cons
    (H := C.graph) (f := C.dist) (fun he => distanceSet_edge_le he) hp.1 hu
    ⟨v, List.mem_of_getLast? hp.2.2.2, lt_of_not_ge hv⟩
  apply Set.Nonempty.ne_empty
  refine ⟨x, hxmem, ?_⟩
  rw [(C.iterate_initialState k).2.2.1]
  exact hx

theorem invar_parents_shortest_paths_iterate (k : ℕ) :
    C.invar_parents_shortest_paths ((C.step)^[k] C.initialState) := by
  intro u hu p v hp
  have hdag := (C.iterate_initialState k).2.2.2
  have hedge : ∀ {a b : V}, (a, b) ∈ C.dag ((C.step)^[k] C.initialState) →
      C.dist b = C.dist a + 1 := by
    intro a b he
    rw [hdag] at he
    exact he.2.1
  have h0 : C.dist u = 0 := distanceSet_eq_zero_iff.2 ⟨hu, C.srcs_subset hu⟩
  have := vwalkBet_add_length hedge hp
  rw [h0, zero_add] at this
  exact this.symm

/-- `invar_dist` for every iterate, by `invar_dist_step` rather than by reading the
DAG description back.  At the start the only reached vertices are the
sources, which the invariant excludes. -/
theorem invar_dist_iterate (k : ℕ) :
    C.invar_dist ((C.step)^[k] C.initialState) := by
  induction k with
  | zero =>
      intro v hv hvdis
      rw [C.discovered_iterate 0] at hvdis
      have h0 : C.dist v = 0 := le_antisymm (by simpa using hvdis) zero_le
      exact absurd (distanceSet_eq_zero_iff.1 h0).1 hv.2
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact C.invar_dist_step_unconditional (C.invar_well_formed_iterate k)
        (C.invar_subsets_iterate k) (C.invar_dist_bounded_iterate k) ih


/-! ### Initialization and the final theorems

The measure-fueled run from the initial state is some iterate with an
empty frontier, so the three correctness theorems are the corresponding
invariants read at that iterate.  That isn't Isabelle's route — the
source feeds its whole-run invariants into the return-state lemmas
above — and both routes are present here. -/

/-- The initial run terminates: its frontier ends up empty. -/
theorem bfs_initialState_current_empty :
    (C.bfs C.initialState).current = C.P.vset.empty :=
  C.bfs_current_empty (C.invar_well_formed_iterate 0) (C.invar_subsets_iterate 0)

/-- Initialization (`initial_state_props`): all eleven invariants hold at the
initial state, and the run from it terminates.  Each invariant is the
`k = 0` case of the iterate theorems above.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`initial_state_props`)][abdulaziz2025graphtraversalafp]. -/
theorem initialState_props :
    C.invar_well_formed C.initialState ∧ C.invar_subsets C.initialState ∧
    C.invar_3_1 C.initialState ∧ C.invar_3_2 C.initialState ∧
    C.invar_3_3 C.initialState ∧ C.invar_current_reachable C.initialState ∧
    C.invar_current_no_out C.initialState ∧ C.invar_dist_bounded C.initialState ∧
    C.invar_goes_through_current C.initialState ∧ C.invar_dist C.initialState ∧
    C.invar_parents_shortest_paths C.initialState ∧
    (C.bfs C.initialState).current = C.P.vset.empty :=
  ⟨C.invar_well_formed_iterate 0, C.invar_subsets_iterate 0, C.invar_3_1_iterate 0,
    C.invar_3_2_iterate 0, C.invar_3_3_iterate 0, C.invar_current_reachable_iterate 0,
    C.invar_current_no_out_iterate 0, C.invar_dist_bounded_iterate 0,
    C.invar_goes_through_current_iterate 0, C.invar_dist_iterate 0,
    C.invar_parents_shortest_paths_iterate 0, C.bfs_initialState_current_empty⟩

private theorem exists_iterate_bfs_initialState :
    ∃ k, C.bfs C.initialState = (C.step)^[k] C.initialState ∧
      C.tSet ((C.step)^[k] C.initialState).current = ∅ := by
  obtain ⟨k, -, hk⟩ := C.bfsFuel_eq_iterate (C.bfsMeasure C.initialState + 1)
    C.initialState
  have h_eq : C.bfs C.initialState = (C.step)^[k] C.initialState := hk
  refine ⟨k, h_eq, ?_⟩
  have hempty : C.tSet (C.bfs C.initialState).current = ∅ := by
    rw [C.bfs_initialState_current_empty]
    exact C.P.vset.set_empty
  rwa [h_eq] at hempty

/-- A vertex that isn't visited by the end (`BFS_correct_1`)
is unreachable from every source.  A walk to it would have to cross the final
frontier, by `invar_goes_through_current`, and that frontier is empty.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_1`)][abdulaziz2025graphtraversalafp]. -/
theorem bfs_correct_unvisited {t : V} (hu : u ∈ C.sources)
    (ht : t ∉ C.tSet (C.bfs C.initialState).visited) :
    ¬ ∃ p, VWalkBet C.graph u p t := by
  obtain ⟨k, h_eq, hcur⟩ := C.exists_iterate_bfs_initialState
  rw [h_eq] at ht
  rintro ⟨p, hp⟩
  have ht' : t ∉ C.discovered ((C.step)^[k] C.initialState) := by
    rintro (h | h)
    · exact ht h
    · rw [hcur] at h
      exact h
  have := C.invar_goes_through_current_iterate k u
    ((C.invar_subsets_iterate k).2.2.2.2 hu) t ht' p hp
  rw [hcur, Set.inter_empty] at this
  exact this rfl

/-- A visited non-source keeps its distance (`BFS_correct_2`): it has the same
distance from the sources in the final DAG as in the graph.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_2`)][abdulaziz2025graphtraversalafp]. -/
theorem bfs_correct_distance {t : V}
    (ht : t ∈ C.tSet (C.bfs C.initialState).visited \ C.sources) :
    distanceSet C.graph C.sources t =
      distanceSet (C.dag (C.bfs C.initialState)) C.sources t := by
  obtain ⟨k, h_eq, -⟩ := C.exists_iterate_bfs_initialState
  rw [h_eq] at ht ⊢
  exact C.invar_dist_iterate k t
    ⟨(C.invar_subsets_iterate k).2.1 ht.1, ht.2⟩ (Or.inl ht.1)

/-- DAG walks are shortest (`BFS_correct_3`): every walk in the final DAG from a
source is shortest in the graph — its edge count is the distance of its
endpoint from the sources.  That's the point of building a DAG rather than a
tree.

Source: [M. Abdulaziz, *Elementary Graph Traversal Algorithms* (theory `BFS_2`,
`BFS_correct_3`)][abdulaziz2025graphtraversalafp]. -/
theorem bfs_correct_shortest {p : List V} (hu : u ∈ C.sources)
    (hp : VWalkBet (C.dag (C.bfs C.initialState)) u p v) :
    ((p.length - 1 : ℕ) : ℕ∞) = distanceSet C.graph C.sources v := by
  obtain ⟨k, h_eq, -⟩ := C.exists_iterate_bfs_initialState
  rw [h_eq] at hp
  exact C.invar_parents_shortest_paths_iterate k u hu p v hp

end BFSContext

end Cslib.Algorithms.Lean.RepresentedGraph
