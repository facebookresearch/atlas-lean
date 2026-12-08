/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded-depth Even–Shiloach trees

Bounded BFS levels, parent invariants, deletion propagation, and heap-free neighbor scans.

Sources: Even and Shiloach, "An On-Line Edge-Deletion Problem", J. ACM 28(1) (1981);
Henzinger, Krinninger and Nanongkai, arXiv:1512.08148 and arXiv:1308.0776, §2.2;
King, "Fully Dynamic Algorithms for Maintaining All-Pairs Shortest Paths and Transitive
Closure in Digraphs", FOCS (1999).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EvenShiloach

/-- Replace levels beyond the depth cutoff by infinity. -/
def cutoff (depth : ℕ) (level : WithTop ℕ) : WithTop ℕ :=
  if level ≤ (depth : WithTop ℕ) then level else ⊤

/-- The breadth-first-search distance from `source` to `vertex` when it is at most `depth`, and
infinity when `vertex` is unreachable or farther than `depth`. -/
def boundedDistance {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (vertex : V) : WithTop ℕ :=
  match (BreadthFirstSearch.bfs graph source).distance vertex with
  | none => ⊤
  | some distance => cutoff depth distance

/-- Levels in `ℕ ∪ {∞}` and optional parents, including temporary propagation states. -/
structure TreeState (V : Type*) where
  level : V → WithTop ℕ
  parent : V → Option V

/-- A parent is present exactly when the vertex is not the root and its level is finite; a
present parent is a neighbour one level lower, and the vertex's level is then positive and at
most `depth`. -/
def ParentAt {V : Type*} (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (level : V → WithTop ℕ) (vertex : V) (parent : Option V) : Prop :=
  (parent = none ↔ vertex = source ∨ level vertex = ⊤) ∧
    ∀ neighbor, parent = some neighbor →
      ∃ distance : ℕ, 0 < distance ∧ distance ≤ depth ∧
        level vertex = (distance : WithTop ℕ) ∧ graph.Edge vertex neighbor ∧
        level neighbor + 1 = level vertex

/-- Every vertex's level is its bounded distance (`boundedDistance`), and every vertex's parent
satisfies `ParentAt`. -/
def IsTree {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (state : TreeState V) : Prop :=
  (∀ vertex, state.level vertex = boundedDistance graph source depth vertex) ∧
    ∀ vertex, ParentAt graph source depth state.level vertex (state.parent vertex)

/-- The edges of `after` are exactly those of `before` other than `left`–`right` and
`right`–`left`, as a relation on edge membership. -/
def DeletesEdge {V : Type*} (before after : DirectedAdjacency V) (left right : V) : Prop :=
  ∀ u v, after.Edge u v ↔ before.Edge u v ∧
    ¬((u = left ∧ v = right) ∨ (u = right ∧ v = left))

/-- The minimum neighboring level plus one; an empty list has minimum infinity. -/
def neighborMinimum {V : Type*} (neighbors : List V) (level : V → WithTop ℕ) : WithTop ℕ :=
  neighbors.foldr (fun neighbor best => min (level neighbor + 1) best) ⊤

/-- The root's level becomes 0; any other vertex takes the larger of its level and the cutoff of
`neighborMinimum` (its neighbours' least level plus one). -/
noncomputable def updatedLevel {V : Type*} (graph : DirectedAdjacency V) (source : V)
    (depth : ℕ) (level : V → WithTop ℕ) (vertex : V) : WithTop ℕ := by
  classical
  exact if vertex = source then 0 else
    max (level vertex) (cutoff depth (neighborMinimum (graph.adjacency vertex) level))

/-- A propagation state: a tree part holding levels and parents, and a FIFO list of pending
examinations. -/
structure Configuration (V : Type*) where
  tree : TreeState V
  pending : List V

/-- Examine the first pending vertex: its level becomes `updatedLevel`, its parent is any one
satisfying `ParentAt`, every other vertex keeps its level and parent, and its neighbours are
appended at the end of the pending list exactly when its level increased. -/
def Examine {V : Type*} (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (before after : Configuration V) : Prop :=
  ∃ vertex rest, before.pending = vertex :: rest ∧
    after.tree.level vertex = updatedLevel graph source depth before.tree.level vertex ∧
    ParentAt graph source depth after.tree.level vertex (after.tree.parent vertex) ∧
    (∀ other, other ≠ vertex → after.tree.level other = before.tree.level other ∧
      after.tree.parent other = before.tree.parent other) ∧
    ((after.tree.level vertex = before.tree.level vertex ∧ after.pending = rest) ∨
      (before.tree.level vertex < after.tree.level vertex ∧
        after.pending = rest ++ graph.adjacency vertex))

/-- A heap-free scan's trial level and index of the next neighbor to inspect. -/
structure ScanPosition where
  level : ℕ
  index : ℕ

/-- While the trial level is at most `depth`, advance the index by one past a failed candidate,
or increase the trial level by one and restart an exhausted scan. -/
def ScanStep {V : Type*} (neighbors : List V) (level : V → WithTop ℕ) (depth : ℕ)
    (before after : ScanPosition) : Prop :=
  before.level ≤ depth ∧
    ((∃ neighbor, neighbors[before.index]? = some neighbor ∧
        level neighbor + 1 ≠ (before.level : WithTop ℕ) ∧
        after = ⟨before.level, before.index + 1⟩) ∨
      (before.index = neighbors.length ∧ after = ⟨before.level + 1, 0⟩))

/-- A scan stops at a neighbour whose level is one less than the trial level, or at any trial
level above `depth`. -/
def ScanFinished {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (depth : ℕ) (position : ScanPosition) : Prop :=
  depth < position.level ∨
    (position.level ≤ depth ∧ ∃ neighbor, neighbors[position.index]? = some neighbor ∧
      level neighbor + 1 = (position.level : WithTop ℕ))

/-- The index is at most the list length, and for every neighbour before that index, its level plus
one differs from `distance`. -/
def PrefixScanned {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (distance index : ℕ) : Prop :=
  index ≤ neighbors.length ∧ ∀ j neighbor, j < index →
    neighbors[j]? = some neighbor → level neighbor + 1 ≠ (distance : WithTop ℕ)

private theorem cutoff_of_le (depth n : ℕ) (h : n ≤ depth) :
    cutoff depth (n : WithTop ℕ) = n := by
  simp [cutoff, h]

private theorem boundedDistance_source {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) :
    boundedDistance graph source depth source = 0 := by
  simp [boundedDistance, BreadthFirstSearch.source_distance, cutoff]

private theorem boundedDistance_finite {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (vertex : V)
    (h : boundedDistance graph source depth vertex ≠ ⊤) :
    ∃ n : ℕ, n ≤ depth ∧ (BreadthFirstSearch.bfs graph source).distance vertex = some n ∧
      boundedDistance graph source depth vertex = n := by
  cases hd : (BreadthFirstSearch.bfs graph source).distance vertex with
  | none => simp [boundedDistance, hd] at h
  | some n =>
      have hn : n ≤ depth := by
        by_contra hn
        simp [boundedDistance, hd, cutoff, hn] at h
      exact ⟨n, hn, rfl, by simp [boundedDistance, hd, cutoff_of_le depth n hn]⟩

private theorem initial_parent_exists {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) (vertex : V) :
    ∃ parent, ParentAt graph source depth (boundedDistance graph source depth) vertex parent := by
  classical
  by_cases hnone : vertex = source ∨ boundedDistance graph source depth vertex = ⊤
  · exact ⟨none, by simp [ParentAt, hnone]⟩
  · have hv : vertex ≠ source := fun h => hnone (Or.inl h)
    have ht : boundedDistance graph source depth vertex ≠ ⊤ := fun h => hnone (Or.inr h)
    obtain ⟨n, hn, hd, hlevel⟩ := boundedDistance_finite graph source depth vertex ht
    obtain ⟨walk, minimal⟩ :=
      (BreadthFirstSearch.distance_eq_some_iff_shortest graph source vertex n).mp hd
    cases n with
    | zero => exact (hv (DirectedAdjacency.walk_zero_iff.mp walk).symm).elim
    | succ n =>
        obtain ⟨neighbor, hprefix, edge⟩ := Relation.RelatesInSteps.succ walk
        obtain ⟨m, hm⟩ :=
          (BreadthFirstSearch.distance_present_iff_reachable graph source neighbor).mpr
          (DirectedAdjacency.reachable_iff_exists_walk.mpr ⟨n, hprefix⟩)
        obtain ⟨neighborWalk, neighborMinimal⟩ :=
          (BreadthFirstSearch.distance_eq_some_iff_shortest graph source neighbor m).mp hm
        have hm_le : m ≤ n := neighborMinimal n hprefix
        have hn_le : n + 1 ≤ m + 1 :=
          minimal (m + 1) (Relation.RelatesInSteps.tail _ _ _ m neighborWalk edge)
        have hmn : m = n := by omega
        subst m
        have hneighbor : boundedDistance graph source depth neighbor = n := by
          simp [boundedDistance, hm, cutoff_of_le depth n (by omega)]
        refine ⟨some neighbor, ?_, ?_⟩
        · simp [hv, ht]
        · intro other hother
          have heq : neighbor = other := Option.some.inj hother
          subst other
          exact ⟨n + 1, by omega, hn, hlevel, undirected _ _ edge,
            by simpa [hneighbor, ← WithTop.coe_add] using hlevel.symm⟩

private theorem initial_tree_exists {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) :
    ∃ initial : TreeState V, IsTree graph source depth initial := by
  classical
  have hp := initial_parent_exists graph source depth undirected
  exact ⟨⟨boundedDistance graph source depth, fun vertex => Classical.choose (hp vertex)⟩,
    fun _ => rfl, fun vertex => Classical.choose_spec (hp vertex)⟩

private theorem neighborMinimum_le {V : Type*} (neighbors : List V)
    (level : V → WithTop ℕ) (vertex : V) (h : vertex ∈ neighbors) :
    neighborMinimum neighbors level ≤ level vertex + 1 := by
  simpa [neighborMinimum, List.foldr_map] using
    (List.min_le_of_le (List.mem_map.mpr ⟨vertex, h, rfl⟩) (le_refl (level vertex + 1)))

private theorem le_neighborMinimum {V : Type*} (neighbors : List V)
    (level : V → WithTop ℕ) (n : WithTop ℕ) :
    n ≤ neighborMinimum neighbors level ↔ ∀ vertex ∈ neighbors, n ≤ level vertex + 1 := by
  constructor
  · intro h vertex hv
    exact h.trans (neighborMinimum_le neighbors level vertex hv)
  · intro h
    simpa [neighborMinimum, List.foldr_map] using
      (List.le_min_of_forall_le (neighbors.map fun vertex => level vertex + 1) n
        (by rintro _ hx; obtain ⟨vertex, hv, rfl⟩ := List.mem_map.mp hx; exact h vertex hv))

private theorem cutoff_mono (depth : ℕ) (a b : WithTop ℕ) (h : a ≤ b) :
    cutoff depth a ≤ cutoff depth b := by
  unfold cutoff
  split_ifs with ha hb hb
  · exact h
  · exact le_top
  · exact (ha (h.trans hb)).elim
  · exact le_refl _

private theorem le_of_le_cutoff (depth n : ℕ) (x : WithTop ℕ) (hn : n ≤ depth)
    (h : (n : WithTop ℕ) ≤ cutoff depth x) : (n : WithTop ℕ) ≤ x := by
  by_cases hx : x ≤ (depth : WithTop ℕ)
  · simpa [cutoff, hx] using h
  · exact (WithTop.coe_le_coe.mpr hn).trans (le_of_lt (lt_of_not_ge hx))

private theorem prefix_advance {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (n index : ℕ) (vertex : V) (hprefix : PrefixScanned neighbors level n index)
    (hget : neighbors[index]? = some vertex) (hfailed : level vertex + 1 ≠ (n : WithTop ℕ)) :
    PrefixScanned neighbors level n (index + 1) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨by omega, ?_⟩
  intro j other hj hother
  by_cases hj' : j < index
  · exact hprefix.2 j other hj' hother
  · have hji : j = index := by omega
    subst j
    have hvo : vertex = other := Option.some.inj (hget.symm.trans hother)
    simpa [← hvo] using hfailed

private theorem scan_exists {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (depth n index : ℕ) (hprefix : PrefixScanned neighbors level n index) :
    ∃ position, Relation.ReflTransGen (ScanStep neighbors level depth) ⟨n, index⟩ position ∧
      ScanFinished neighbors level depth position := by
  generalize hbudget : depth + 1 - n = budget
  induction budget using Nat.strong_induction_on generalizing n index with
  | ind budget ih =>
      by_cases hn : depth < n
      · exact ⟨⟨n, index⟩, .refl, Or.inl hn⟩
      · have hn' : n ≤ depth := by omega
        generalize hremaining : neighbors.length - index = remaining
        induction remaining using Nat.strong_induction_on generalizing index with
        | ind remaining ji =>
            by_cases hi : index < neighbors.length
            · let vertex := neighbors[index]
              have hget : neighbors[index]? = some vertex := List.getElem?_eq_getElem hi
              by_cases hmatch : level vertex + 1 = (n : WithTop ℕ)
              · exact ⟨⟨n, index⟩, .refl, Or.inr ⟨hn', vertex, hget, hmatch⟩⟩
              · obtain ⟨position, hreach, hfinished⟩ := ji (neighbors.length - (index + 1))
                  (by omega) (index + 1)
                  (prefix_advance neighbors level n index vertex hprefix hget hmatch) rfl
                exact ⟨position, hreach.head ⟨hn', Or.inl ⟨vertex, hget, hmatch, rfl⟩⟩, hfinished⟩
            · have hi' : index = neighbors.length := by have := hprefix.1; omega
              obtain ⟨position, hreach, hfinished⟩ := ih (depth + 1 - (n + 1)) (by omega)
                (n + 1) 0 ⟨Nat.zero_le _, by simp⟩ rfl
              exact ⟨position, hreach.head ⟨hn', Or.inr ⟨hi', rfl⟩⟩, hfinished⟩

private theorem scan_step_invariant {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (depth : ℕ) (before after : ScanPosition) (hstep : ScanStep neighbors level depth before after)
    (hprefix : PrefixScanned neighbors level before.level before.index)
    (hbound : (before.level : WithTop ℕ) ≤ neighborMinimum neighbors level) :
    PrefixScanned neighbors level after.level after.index ∧
      (after.level : WithTop ℕ) ≤ neighborMinimum neighbors level := by
  rcases hstep with ⟨hdepth, ⟨vertex, hget, hfailed, rfl⟩ | ⟨hindex, rfl⟩⟩
  · exact ⟨prefix_advance neighbors level _ _ vertex hprefix hget hfailed, hbound⟩
  · refine ⟨⟨Nat.zero_le _, by simp⟩, (le_neighborMinimum neighbors level _).mpr ?_⟩
    intro vertex hv
    obtain ⟨j, hj, hvertex⟩ := List.mem_iff_getElem.mp hv
    have hget : neighbors[j]? = some vertex := by simpa [hvertex] using List.getElem?_eq_getElem hj
    have hfailed := hprefix.2 j vertex (by omega) hget
    have hle := (le_neighborMinimum neighbors level _).mp hbound vertex hv
    cases hc : level vertex + 1 with
    | top => simp
    | coe m =>
        rw [hc] at hfailed hle
        have hle' : before.level ≤ m := WithTop.coe_le_coe.mp hle
        have hne : m ≠ before.level := by simpa using hfailed
        have hs : before.level + 1 ≤ m := by omega
        exact WithTop.coe_le_coe.mpr hs

private theorem scan_agrees {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (depth n index : ℕ) (position : ScanPosition)
    (hprefix : PrefixScanned neighbors level n index)
    (hbound : (n : WithTop ℕ) ≤ neighborMinimum neighbors level)
    (hreach : Relation.ReflTransGen (ScanStep neighbors level depth) ⟨n, index⟩ position)
    (hfinished : ScanFinished neighbors level depth position) :
    cutoff depth position.level = cutoff depth (neighborMinimum neighbors level) := by
  have hinvariant : PrefixScanned neighbors level position.level position.index ∧
      (position.level : WithTop ℕ) ≤ neighborMinimum neighbors level := by
    clear hfinished
    induction hreach with
    | refl => exact ⟨hprefix, hbound⟩
    | @tail before after hreach hstep ih =>
        exact scan_step_invariant neighbors level depth before after hstep ih.1 ih.2
  rcases hfinished with hdepth | ⟨hdepth, vertex, hget, hmatch⟩
  · have hnot : ¬ neighborMinimum neighbors level ≤ (depth : WithTop ℕ) := by
      intro h
      have hle := hinvariant.2.trans h
      have hle' : position.level ≤ depth := WithTop.coe_le_coe.mp hle
      omega
    simp [cutoff, hnot, Nat.not_le.mpr hdepth]
  · have hv : vertex ∈ neighbors := by
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      exact heq ▸ List.getElem_mem hi
    have heq : neighborMinimum neighbors level = (position.level : WithTop ℕ) :=
      le_antisymm (by simpa [hmatch] using neighborMinimum_le neighbors level vertex hv)
        hinvariant.2
    rw [heq]

private theorem local_scan_correct {V : Type*} (graph : DirectedAdjacency V) (source : V)
    (depth : ℕ) (level : V → WithTop ℕ) (vertex : V) (hv : vertex ≠ source)
    (hbound : level vertex ≤ cutoff depth (neighborMinimum (graph.adjacency vertex) level))
    (hvalid : level vertex = ⊤ ∨ level vertex ≤ (depth : WithTop ℕ))
    (n index : ℕ) (hn : level vertex = (n : WithTop ℕ))
    (hprefix : PrefixScanned (graph.adjacency vertex) level n index) :
    (∃ position, Relation.ReflTransGen (ScanStep (graph.adjacency vertex) level depth)
      ⟨n, index⟩ position ∧ ScanFinished (graph.adjacency vertex) level depth position) ∧
    (∀ position, Relation.ReflTransGen (ScanStep (graph.adjacency vertex) level depth)
      ⟨n, index⟩ position → ScanFinished (graph.adjacency vertex) level depth position →
      cutoff depth position.level = updatedLevel graph source depth level vertex) := by
  have hdepth : n ≤ depth := by
    rcases hvalid with htop | hle
    · simp [hn] at htop
    · rw [hn] at hle
      exact WithTop.coe_le_coe.mp hle
  have hmin : (n : WithTop ℕ) ≤ neighborMinimum (graph.adjacency vertex) level :=
    le_of_le_cutoff depth n _ hdepth (by simpa [hn] using hbound)
  refine ⟨scan_exists (graph.adjacency vertex) level depth n index hprefix, ?_⟩
  intro position hreach hfinished
  rw [scan_agrees (graph.adjacency vertex) level depth n index position
    hprefix hmin hreach hfinished]
  simp [updatedLevel, hv, max_eq_right hbound]

private theorem boundedDistance_valid {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (vertex : V) :
    boundedDistance graph source depth vertex = ⊤ ∨
      boundedDistance graph source depth vertex ≤ (depth : WithTop ℕ) := by
  by_cases h : boundedDistance graph source depth vertex = ⊤
  · exact Or.inl h
  · obtain ⟨n, hn, _, hlevel⟩ := boundedDistance_finite graph source depth vertex h
    exact Or.inr (by simpa [hlevel] using WithTop.coe_le_coe.mpr hn)

private theorem boundedDistance_le_walk {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (vertex : V) (n : ℕ)
    (walk : graph.Walk n source vertex) :
    boundedDistance graph source depth vertex ≤ cutoff depth n := by
  obtain ⟨m, hm⟩ := (BreadthFirstSearch.distance_present_iff_reachable graph source vertex).mpr
    (DirectedAdjacency.reachable_iff_exists_walk.mpr ⟨n, walk⟩)
  have hmn :=
    ((BreadthFirstSearch.distance_eq_some_iff_shortest graph source vertex m).mp hm).2 n walk
  simpa [boundedDistance, hm] using cutoff_mono depth (m : WithTop ℕ) n (WithTop.coe_le_coe.mpr hmn)

private theorem boundedDistance_mono {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (before after : DirectedAdjacency V) (source : V) (depth : ℕ)
    (hsub : ∀ u v, after.Edge u v → before.Edge u v) (vertex : V) :
    boundedDistance before source depth vertex ≤ boundedDistance after source depth vertex := by
  by_cases ht : boundedDistance after source depth vertex = ⊤
  · simp [ht]
  · obtain ⟨n, hn, hd, heq⟩ := boundedDistance_finite after source depth vertex ht
    have hw := ((BreadthFirstSearch.distance_eq_some_iff_shortest after source vertex n).mp hd).1
    have hwalk : before.Walk n source vertex := by
      simpa using Relation.RelatesInSteps.map id (fun u v h => hsub u v h) hw
    simpa [heq, cutoff_of_le depth n hn] using
      boundedDistance_le_walk before source depth vertex n hwalk

private theorem boundedDistance_edge {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) (u v : V) (edge : graph.Edge u v) :
    boundedDistance graph source depth u ≤
      cutoff depth (boundedDistance graph source depth v + 1) := by
  by_cases ht : boundedDistance graph source depth v = ⊤
  · simp [ht, cutoff]
  · obtain ⟨n, hn, hd, heq⟩ := boundedDistance_finite graph source depth v ht
    have hw := ((BreadthFirstSearch.distance_eq_some_iff_shortest graph source v n).mp hd).1
    have hwalk : graph.Walk (n + 1) source u :=
      Relation.RelatesInSteps.tail _ _ _ n hw (undirected u v edge)
    simpa [heq, ← WithTop.coe_add] using boundedDistance_le_walk graph source depth u (n + 1) hwalk

private theorem neighborMinimum_mono {V : Type*} (neighbors : List V)
    (a b : V → WithTop ℕ) (h : ∀ vertex ∈ neighbors, a vertex ≤ b vertex) :
    neighborMinimum neighbors a ≤ neighborMinimum neighbors b := by
  induction neighbors with
  | nil => rfl
  | cons vertex rest ih =>
      simp only [neighborMinimum, List.foldr_cons]
      exact min_le_min (add_le_add (h vertex (by simp)) (le_refl 1))
        (ih (fun v hv => h v (by simp [hv])))

private theorem neighborMinimum_congr {V : Type*} (neighbors : List V)
    (a b : V → WithTop ℕ) (h : ∀ vertex ∈ neighbors, a vertex = b vertex) :
    neighborMinimum neighbors a = neighborMinimum neighbors b := by
  exact le_antisymm (neighborMinimum_mono neighbors a b (fun v hv => (h v hv).le))
    (neighborMinimum_mono neighbors b a (fun v hv => (h v hv).ge))

private theorem cutoff_min (depth : ℕ) (a b : WithTop ℕ) :
    cutoff depth (min a b) = min (cutoff depth a) (cutoff depth b) := by
  have hm : Monotone (cutoff depth) := fun x y h => cutoff_mono depth x y h
  exact hm.map_min

private theorem le_cutoff_neighborMinimum {V : Type*} (neighbors : List V)
    (level : V → WithTop ℕ) (depth : ℕ) (a : WithTop ℕ)
    (h : ∀ vertex ∈ neighbors, a ≤ cutoff depth (level vertex + 1)) :
    a ≤ cutoff depth (neighborMinimum neighbors level) := by
  induction neighbors with
  | nil => simp [neighborMinimum, cutoff]
  | cons vertex rest ih =>
      simp only [neighborMinimum, List.foldr_cons, cutoff_min]
      exact le_min (h vertex (by simp)) (ih (fun v hv => h v (by simp [hv])))

private theorem upper_update {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (level : V → WithTop ℕ)
    (hbound : ∀ vertex, level vertex ≤ boundedDistance graph source depth vertex) (vertex : V)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) :
    updatedLevel graph source depth level vertex ≤ boundedDistance graph source depth vertex := by
  classical
  by_cases hv : vertex = source
  · subst vertex
    simp [updatedLevel, boundedDistance_source]
  · by_cases ht : boundedDistance graph source depth vertex = ⊤
    · simp [ht]
    · obtain ⟨parent, hp⟩ := initial_parent_exists graph source depth undirected vertex
      have hparent : parent ≠ none := fun h => (hp.1.mp h).elim hv ht
      obtain ⟨neighbor, rfl⟩ := Option.ne_none_iff_exists'.mp hparent
      obtain ⟨n, hn, hdepth, hlevel, edge, hneighbor⟩ := hp.2 neighbor rfl
      have hmin : neighborMinimum (graph.adjacency vertex) level ≤ (n : WithTop ℕ) :=
        (neighborMinimum_le _ level neighbor edge).trans
          (by
            calc
              level neighbor + 1 ≤ boundedDistance graph source depth neighbor + 1 :=
                add_le_add (hbound neighbor) (le_refl 1)
              _ = (n : WithTop ℕ) := hneighbor.trans hlevel)
      have hcut := cutoff_mono depth _ _ hmin
      rw [cutoff_of_le depth n hdepth, ← hlevel] at hcut
      simpa [updatedLevel, hv] using max_le (hbound vertex) hcut

private def PropagationInvariant {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (current : Configuration V) : Prop :=
  current.tree.level source = 0 ∧
  (∀ vertex, initial.level vertex ≤ current.tree.level vertex ∧
    current.tree.level vertex ≤ boundedDistance graph source depth vertex ∧
    (current.tree.level vertex = ⊤ ∨ current.tree.level vertex ≤ (depth : WithTop ℕ))) ∧
  ∀ vertex, vertex ≠ source → current.tree.level vertex ≤
    cutoff depth (neighborMinimum (graph.adjacency vertex) current.tree.level)

private theorem propagation_start {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (before after : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (htree : IsTree before source depth initial)
    (undirected : ∀ u v, before.Edge u v → before.Edge v u)
    (hsub : ∀ u v, after.Edge u v → before.Edge u v) (pending : List V) :
    PropagationInvariant after source depth initial ⟨initial, pending⟩ := by
  refine ⟨by simpa [htree.1 source] using boundedDistance_source before source depth, ?_, ?_⟩
  · intro vertex
    refine ⟨le_refl _, ?_, ?_⟩
    · rw [htree.1 vertex]
      exact boundedDistance_mono before after source depth hsub vertex
    · rw [htree.1 vertex]
      exact boundedDistance_valid before source depth vertex
  · intro vertex hv
    apply le_cutoff_neighborMinimum
    intro neighbor hneighbor
    simpa only [htree.1] using boundedDistance_edge before source depth undirected vertex neighbor
      (hsub vertex neighbor hneighbor)

private theorem propagation_step {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) (loopless : ∀ v, ¬ graph.Edge v v)
    (before after : Configuration V)
    (hinvariant : PropagationInvariant graph source depth initial before)
    (hstep : Examine graph source depth before after) :
    PropagationInvariant graph source depth initial after := by
  classical
  rcases hstep with ⟨vertex, rest, hpending, hupdate, hparent, hother, hqueue⟩
  have hmono : ∀ other, before.tree.level other ≤ after.tree.level other := by
    intro other
    by_cases ho : other = vertex
    · subst other
      rcases hqueue with ⟨heq, _⟩ | ⟨hlt, _⟩
      · exact heq.ge
      · exact hlt.le
    · exact (hother other ho).1.ge
  refine ⟨?_, ?_, ?_⟩
  · by_cases hs : source = vertex
    · rw [hs, hupdate]
      simp [updatedLevel, hs]
    · rw [(hother source hs).1, hinvariant.1]
  · intro other
    refine ⟨(hinvariant.2.1 other).1.trans (hmono other), ?_, ?_⟩
    · by_cases ho : other = vertex
      · subst other
        rw [hupdate]
        exact upper_update graph source depth before.tree.level (fun v => (hinvariant.2.1 v).2.1)
          vertex undirected
      · rw [(hother other ho).1]
        exact (hinvariant.2.1 other).2.1
    · by_cases ho : other = vertex
      · subst other
        by_cases hs : vertex = source
        · rw [hupdate]
          simp [updatedLevel, hs]
        · have hb := hinvariant.2.2 vertex hs
          rw [hupdate]
          simp only [updatedLevel, hs, ↓reduceIte, max_eq_right hb]
          unfold cutoff
          split_ifs with hc
          · exact Or.inr hc
          · exact Or.inl rfl
      · rw [(hother other ho).1]
        exact (hinvariant.2.1 other).2.2
  · intro other hs
    by_cases ho : other = vertex
    · subst other
      have hb := hinvariant.2.2 vertex hs
      have heq : neighborMinimum (graph.adjacency vertex) before.tree.level =
          neighborMinimum (graph.adjacency vertex) after.tree.level := by
        apply neighborMinimum_congr
        intro neighbor hn
        exact (hother neighbor (fun heq => loopless vertex (heq ▸ hn))).1.symm
      have hu : after.tree.level vertex =
          cutoff depth (neighborMinimum (graph.adjacency vertex) before.tree.level) := by
        simpa [updatedLevel, hs, max_eq_right hb] using hupdate
      rw [hu, heq]
    · rw [(hother other ho).1]
      exact (hinvariant.2.2 other hs).trans
        (cutoff_mono depth _ _ (neighborMinimum_mono _ _ _ (fun v _ => hmono v)))

private theorem deleted_undirected {V : Type*} (before after : DirectedAdjacency V)
    (left right : V) (undirected : ∀ u v, before.Edge u v → before.Edge v u)
    (hdelete : DeletesEdge before after left right) :
    ∀ u v, after.Edge u v → after.Edge v u := by
  intro u v h
  obtain ⟨hedge, hnot⟩ := (hdelete u v).mp h
  apply (hdelete v u).mpr
  refine ⟨undirected u v hedge, ?_⟩
  rintro (⟨hvl, hur⟩ | ⟨hvr, hul⟩)
  · exact hnot (Or.inr ⟨hur, hvl⟩)
  · exact hnot (Or.inl ⟨hul, hvr⟩)

private theorem propagation_reachable {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (before after : DirectedAdjacency V) (source : V) (depth : ℕ) (left right : V)
    (undirected : ∀ u v, before.Edge u v → before.Edge v u) (loopless : ∀ v, ¬ before.Edge v v)
    (hdelete : DeletesEdge before after left right) (initial : TreeState V)
    (htree : IsTree before source depth initial) (current : Configuration V)
    (hreach : Relation.ReflTransGen (Examine after source depth) ⟨initial, [left, right]⟩ current) :
    PropagationInvariant after source depth initial current := by
  induction hreach with
  | refl =>
      exact propagation_start before after source depth initial htree undirected
        (fun u v h => ((hdelete u v).mp h).1) [left, right]
  | @tail previous current hreach hstep ih =>
      exact propagation_step after source depth initial
        (deleted_undirected before after left right undirected hdelete)
        (fun v h => loopless v ((hdelete v v).mp h).1) previous current ih hstep

private def remainingLevel (depth : ℕ) (level : WithTop ℕ) : ℕ :=
  match level with
  | ⊤ => 0
  | (n : ℕ) => depth + 1 - n

private theorem remainingLevel_mono (depth : ℕ) (a b : WithTop ℕ) (h : a ≤ b) :
    remainingLevel depth b ≤ remainingLevel depth a := by
  cases a with
  | top => have hb : b = ⊤ := top_le_iff.mp h; simp [hb, remainingLevel]
  | coe n =>
      cases b with
      | top => simp [remainingLevel]
      | coe m =>
          have hnm : n ≤ m := WithTop.coe_le_coe.mp h
          simp only [remainingLevel]
          omega

private theorem remainingLevel_strict (depth : ℕ) (a b : WithTop ℕ) (h : a < b)
    (hvalid : a = ⊤ ∨ a ≤ (depth : WithTop ℕ)) :
    remainingLevel depth b < remainingLevel depth a := by
  cases a with
  | top => simp at h
  | coe n =>
      have hn : n ≤ depth := by simpa using hvalid
      cases b with
      | top => simp only [remainingLevel]; omega
      | coe m =>
          have hnm : n < m := WithTop.coe_lt_coe.mp h
          simp only [remainingLevel]
          omega

private noncomputable def remainingSum {V : Type*} (graph : DirectedAdjacency V)
    (depth : ℕ) (current : Configuration V) : ℕ := by
  classical
  exact graph.vertices.toFinset.sum (fun vertex => remainingLevel depth (current.tree.level vertex))

private noncomputable def queueWeight {V : Type*} (graph : DirectedAdjacency V) : ℕ := by
  classical
  exact graph.vertices.toFinset.sum (fun vertex => (graph.adjacency vertex).length) + 1

private noncomputable def propagationPotential {V : Type*} (graph : DirectedAdjacency V)
    (depth : ℕ) (current : Configuration V) : ℕ :=
  queueWeight graph * remainingSum graph depth current + current.pending.length

private theorem potential_decreases {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (before after : Configuration V)
    (hinvariant : PropagationInvariant graph source depth initial before)
    (hstep : Examine graph source depth before after) :
    propagationPotential graph depth after < propagationPotential graph depth before := by
  classical
  rcases hstep with ⟨vertex, rest, hpending, _, _, hother, hqueue⟩
  have hmem : vertex ∈ graph.vertices.toFinset := by simp [graph.vertices_complete]
  have hweight : (graph.adjacency vertex).length < queueWeight graph := by
    have h := Finset.single_le_sum (fun v (_ : v ∈ graph.vertices.toFinset) =>
      Nat.zero_le (graph.adjacency v).length) hmem
    unfold queueWeight
    omega
  have hmono : ∀ other, before.tree.level other ≤ after.tree.level other := by
    intro other
    by_cases ho : other = vertex
    · subst other
      rcases hqueue with ⟨heq, _⟩ | ⟨hlt, _⟩
      · exact heq.ge
      · exact hlt.le
    · exact (hother other ho).1.ge
  have hsum : remainingSum graph depth after ≤ remainingSum graph depth before :=
    Finset.sum_le_sum (fun v _ => remainingLevel_mono depth _ _ (hmono v))
  rcases hqueue with ⟨heq, hrest⟩ | ⟨hlt, hrest⟩
  · have hprod := Nat.mul_le_mul_left (queueWeight graph) hsum
    unfold propagationPotential
    rw [hrest, hpending, List.length_cons]
    omega
  · have hsumlt : remainingSum graph depth after < remainingSum graph depth before :=
      Finset.sum_lt_sum (fun v _ => remainingLevel_mono depth _ _ (hmono v))
        ⟨vertex, hmem, remainingLevel_strict depth _ _ hlt (hinvariant.2.1 vertex).2.2⟩
    have hprod := Nat.mul_le_mul_left (queueWeight graph) (Nat.succ_le_of_lt hsumlt)
    rw [Nat.mul_succ] at hprod
    unfold propagationPotential
    rw [hrest, hpending, List.length_cons, List.length_append]
    omega

private theorem propagation_accessible {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (start : Configuration V)
    (hinvariant : ∀ current, Relation.ReflTransGen (Examine graph source depth) start current →
      PropagationInvariant graph source depth initial current)
    (current : Configuration V)
    (hreach : Relation.ReflTransGen (Examine graph source depth) start current) :
    Acc (fun after before => Examine graph source depth before after) current := by
  generalize hpotential : propagationPotential graph depth current = potential
  induction potential using Nat.strong_induction_on generalizing current with
  | ind potential ih =>
      apply Acc.intro
      intro after hstep
      exact ih (propagationPotential graph depth after)
        (by simpa [hpotential] using
          (potential_decreases graph source depth initial current after
            (hinvariant current hreach) hstep)) after (hreach.tail hstep) rfl

private theorem neighborMinimum_attained {V : Type*} (neighbors : List V)
    (level : V → WithTop ℕ) (n : ℕ) (heq : neighborMinimum neighbors level = (n : WithTop ℕ)) :
    ∃ vertex ∈ neighbors, level vertex + 1 = (n : WithTop ℕ) := by
  induction neighbors with
  | nil => simp [neighborMinimum] at heq
  | cons vertex rest ih =>
      change min (level vertex + 1) (neighborMinimum rest level) = (n : WithTop ℕ) at heq
      by_cases h : level vertex + 1 ≤ neighborMinimum rest level
      · exact ⟨vertex, by simp, by simpa [min_eq_left h] using heq⟩
      · obtain ⟨other, ho, hlevel⟩ := ih (by simpa [min_eq_right (le_of_not_ge h)] using heq)
        exact ⟨other, by simp [ho], hlevel⟩

open scoped Classical in
private theorem examination_parent_exists {V : Type*} (graph : DirectedAdjacency V)
    (source : V) (depth : ℕ) (level : V → WithTop ℕ) (vertex : V)
    (loopless : ∀ v, ¬ graph.Edge v v)
    (hbound : vertex ≠ source → level vertex ≤
      cutoff depth (neighborMinimum (graph.adjacency vertex) level)) :
    ∃ parent, ParentAt graph source depth
      (fun other =>
        if other = vertex then updatedLevel graph source depth level vertex else level other)
      vertex parent := by
  classical
  let next := updatedLevel graph source depth level vertex
  by_cases hnone : vertex = source ∨ next = ⊤
  · refine ⟨none, ?_⟩
    simpa [ParentAt, next] using hnone
  · have hv : vertex ≠ source := fun h => hnone (Or.inl h)
    have ht : next ≠ ⊤ := fun h => hnone (Or.inr h)
    have hu : next = cutoff depth (neighborMinimum (graph.adjacency vertex) level) := by
      simp [next, updatedLevel, hv, max_eq_right (hbound hv)]
    have hmin : neighborMinimum (graph.adjacency vertex) level ≤ (depth : WithTop ℕ) := by
      by_contra h
      simp [hu, cutoff, h] at ht
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
    have hlevel : neighborMinimum (graph.adjacency vertex) level = (n : WithTop ℕ) := by
      simpa [hu, cutoff, hmin] using hn.symm
    obtain ⟨neighbor, hedge, hneighbor⟩ := neighborMinimum_attained _ level n hlevel
    have hnv : neighbor ≠ vertex := fun h => loopless vertex (h ▸ hedge)
    have hnpos : 0 < n := by
      cases hl : level neighbor with
      | top => simp [hl] at hneighbor
      | coe m =>
          have hm : m + 1 = n := by
            rw [hl] at hneighbor
            apply WithTop.coe_injective (α := ℕ)
            rw [WithTop.coe_add, WithTop.coe_one]
            exact hneighbor
          omega
    have hndepth : n ≤ depth := WithTop.coe_le_coe.mp (by simpa [hlevel] using hmin)
    refine ⟨some neighbor, ?_, ?_⟩
    · dsimp only
      simp only [ite_true]
      change (some neighbor = none ↔ vertex = source ∨ next = ⊤)
      simp [hv, ht]
    · intro other hother
      have heq : neighbor = other := Option.some.inj hother
      subst other
      exact ⟨n, hnpos, hndepth, by simpa [next] using hn.symm, hedge,
        by simpa [hnv, next] using hneighbor.trans hn⟩

private theorem examination_exists {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (current : Configuration V) (loopless : ∀ v, ¬ graph.Edge v v)
    (hinvariant : PropagationInvariant graph source depth initial current)
    (hqueue : current.pending ≠ []) :
    ∃ after, Examine graph source depth current after := by
  classical
  cases hpending : current.pending with
  | nil => exact (hqueue hpending).elim
  | cons vertex rest =>
      let next := updatedLevel graph source depth current.tree.level vertex
      let level := fun other => if other = vertex then next else current.tree.level other
      obtain ⟨parent, hparent⟩ :=
        examination_parent_exists graph source depth current.tree.level vertex
          loopless (hinvariant.2.2 vertex)
      let tree : TreeState V :=
        ⟨level, fun other => if other = vertex then parent else current.tree.parent other⟩
      have hmono : current.tree.level vertex ≤ next := by
        by_cases hs : vertex = source
        · subst vertex
          simp [next, updatedLevel, hinvariant.1]
        · simp [next, updatedLevel, hs]
      by_cases heq : next = current.tree.level vertex
      · refine ⟨⟨tree, rest⟩, vertex, rest, hpending,
          by simp [tree, level, next], ?_, ?_, Or.inl ?_⟩
        · simpa [tree, level, next] using hparent
        · intro other ho
          simp [tree, level, ho]
        · exact ⟨by simpa [tree, level] using heq, rfl⟩
      · refine ⟨⟨tree, rest ++ graph.adjacency vertex⟩, vertex, rest, hpending,
          by simp [tree, level, next], ?_, ?_, Or.inr ?_⟩
        · simpa [tree, level, next] using hparent
        · intro other ho
          simp [tree, level, ho]
        · exact ⟨by simpa [tree, level] using lt_of_le_of_ne hmono (Ne.symm heq), rfl⟩

private theorem terminal_reachable {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (start : Configuration V) (loopless : ∀ v, ¬ graph.Edge v v)
    (hinvariant : ∀ current, Relation.ReflTransGen (Examine graph source depth) start current →
      PropagationInvariant graph source depth initial current)
    (current : Configuration V)
    (hacc : Acc (fun after before => Examine graph source depth before after) current)
    (hreach : Relation.ReflTransGen (Examine graph source depth) start current) :
    ∃ final, Relation.ReflTransGen (Examine graph source depth) current final ∧
      final.pending = [] := by
  induction hacc with
  | intro current hacc ih =>
      by_cases hqueue : current.pending = []
      · exact ⟨current, .refl, hqueue⟩
      · obtain ⟨after, hstep⟩ := examination_exists graph source depth initial current loopless
          (hinvariant current hreach) hqueue
        obtain ⟨final, hfinal, hfinished⟩ := ih after hstep (hreach.tail hstep)
        exact ⟨final, hfinal.head hstep, hfinished⟩

private theorem parentAt_transfer {V : Type*} (graph : DirectedAdjacency V) (source : V)
    (depth : ℕ) (before after : V → WithTop ℕ) (vertex : V) (parent : Option V)
    (hvertex : before vertex = after vertex)
    (hneighbors : ∀ neighbor, graph.Edge vertex neighbor → before neighbor = after neighbor)
    (hparent : ParentAt graph source depth before vertex parent) :
    ParentAt graph source depth after vertex parent := by
  refine ⟨by simpa [hvertex] using hparent.1, ?_⟩
  intro neighbor hsome
  obtain ⟨n, hn, hdepth, hlevel, hedge, hchain⟩ := hparent.2 neighbor hsome
  exact ⟨n, hn, hdepth, hvertex.symm.trans hlevel, hedge,
    by rw [← hvertex, ← hneighbors neighbor hedge]; exact hchain⟩

private theorem parents_start {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (before after : DirectedAdjacency V) (source : V) (depth : ℕ) (left right : V)
    (hdelete : DeletesEdge before after left right) (initial : TreeState V)
    (htree : IsTree before source depth initial) (vertex : V) (hnot : vertex ∉ [left, right]) :
    ParentAt after source depth initial.level vertex (initial.parent vertex) := by
  have hleft : vertex ≠ left := by simpa using fun h => hnot (by simp [h])
  have hright : vertex ≠ right := by simpa using fun h => hnot (by simp [h])
  refine ⟨(htree.2 vertex).1, ?_⟩
  intro neighbor hsome
  obtain ⟨n, hn, hdepth, hlevel, hedge, hchain⟩ := (htree.2 vertex).2 neighbor hsome
  exact ⟨n, hn, hdepth, hlevel, (hdelete vertex neighbor).mpr
    ⟨hedge, by
      rintro (⟨hl, _⟩ | ⟨hr, _⟩)
      · exact hleft hl
      · exact hright hr⟩, hchain⟩

private theorem parents_step {V : Type*} (graph : DirectedAdjacency V) (source : V)
    (depth : ℕ) (undirected : ∀ u v, graph.Edge u v → graph.Edge v u)
    (before after : Configuration V)
    (hparents : ∀ vertex, vertex ∉ before.pending →
      ParentAt graph source depth before.tree.level vertex (before.tree.parent vertex))
    (hstep : Examine graph source depth before after) :
    ∀ vertex, vertex ∉ after.pending →
      ParentAt graph source depth after.tree.level vertex (after.tree.parent vertex) := by
  rcases hstep with ⟨examined, rest, hpending, _, hparent, hother, hqueue⟩
  intro vertex hnot
  by_cases hv : vertex = examined
  · subst vertex
    exact hparent
  · have hnotrest : vertex ∉ rest := by
      rcases hqueue with ⟨_, hrest⟩ | ⟨_, hrest⟩
      · simpa [hrest] using hnot
      · intro h
        exact hnot (by simp [hrest, h])
    have hnotbefore : vertex ∉ before.pending := by simp [hpending, hv, hnotrest]
    rw [(hother vertex hv).2]
    apply parentAt_transfer graph source depth before.tree.level after.tree.level vertex
      (before.tree.parent vertex) (hother vertex hv).1.symm
    · intro neighbor hedge
      by_cases hn : neighbor = examined
      · subst neighbor
        rcases hqueue with ⟨heq, _⟩ | ⟨_, hrest⟩
        · exact heq.symm
        · apply False.elim
          apply hnot
          rw [hrest]
          exact List.mem_append_right _ (undirected _ _ hedge)
      · exact (hother neighbor hn).1.symm
    · exact hparents vertex hnotbefore

private theorem parents_reachable {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (before after : DirectedAdjacency V) (source : V) (depth : ℕ) (left right : V)
    (undirected : ∀ u v, before.Edge u v → before.Edge v u)
    (hdelete : DeletesEdge before after left right) (initial : TreeState V)
    (htree : IsTree before source depth initial) (current : Configuration V)
    (hreach : Relation.ReflTransGen (Examine after source depth) ⟨initial, [left, right]⟩ current) :
    ∀ vertex, vertex ∉ current.pending →
      ParentAt after source depth current.tree.level vertex (current.tree.parent vertex) := by
  induction hreach with
  | refl => exact parents_start before after source depth left right hdelete initial htree
  | @tail previous current hreach hstep ih =>
      exact parents_step after source depth
        (deleted_undirected before after left right undirected hdelete)
        previous current ih hstep

private theorem parent_walk {V : Type*} (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (state : TreeState V) (undirected : ∀ u v, graph.Edge u v → graph.Edge v u)
    (hparents : ∀ vertex, ParentAt graph source depth state.level vertex (state.parent vertex))
    (hroot : state.level source = 0) (vertex : V) (n : ℕ)
    (hn : state.level vertex = (n : WithTop ℕ)) :
    graph.Walk n source vertex := by
  induction n using Nat.strong_induction_on generalizing vertex with
  | ind n ih =>
      by_cases hv : vertex = source
      · subst vertex
        have hzero : n = 0 := WithTop.coe_eq_zero.mp (hn.symm.trans hroot)
        subst n
        exact Relation.RelatesInSteps.refl source
      · have hnot : state.parent vertex ≠ none := by
          intro h
          rcases (hparents vertex).1.mp h with hs | ht
          · exact hv hs
          · simp [hn] at ht
        obtain ⟨neighbor, hsome⟩ := Option.ne_none_iff_exists'.mp hnot
        obtain ⟨d, hd, hdepth, hlevel, hedge, hchain⟩ := (hparents vertex).2 neighbor hsome
        have hdn : d = n := WithTop.coe_injective (α := ℕ) (hlevel.symm.trans hn)
        subst d
        cases hm : state.level neighbor with
        | top => simp [hm, hn] at hchain
        | coe m =>
            have hmn : m + 1 = n := by
              rw [hm, hn] at hchain
              apply WithTop.coe_injective (α := ℕ)
              rw [WithTop.coe_add, WithTop.coe_one]
              exact hchain
            have hwalk := ih m (by omega) neighbor hm
            simpa [hmn] using Relation.RelatesInSteps.tail _ _ _ m hwalk (undirected _ _ hedge)

private theorem terminal_tree {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (initial : TreeState V)
    (current : Configuration V) (undirected : ∀ u v, graph.Edge u v → graph.Edge v u)
    (hinvariant : PropagationInvariant graph source depth initial current)
    (hparents : ∀ vertex,
      ParentAt graph source depth current.tree.level vertex (current.tree.parent vertex)) :
    IsTree graph source depth current.tree := by
  refine ⟨?_, hparents⟩
  intro vertex
  apply le_antisymm (hinvariant.2.1 vertex).2.1
  cases hn : current.tree.level vertex with
  | top => simp
  | coe n =>
      have hdepth : n ≤ depth := by simpa [hn] using (hinvariant.2.1 vertex).2.2
      have hw :=
        parent_walk graph source depth current.tree undirected hparents hinvariant.1 vertex n hn
      simpa [cutoff_of_le depth n hdepth] using
        boundedDistance_le_walk graph source depth vertex n hw

/-- **Bounded-depth Even–Shiloach trees under edge deletion.** A finite undirected unweighted
 graph without self-loops admits the bounded BFS distance and parent invariant, and examining
 a deleted edge's endpoints followed by neighbor notifications terminates and restores that
 invariant. Levels never decrease, the root stays at zero, and infinity includes both unreachable
 vertices and vertices past the cutoff, including when the cutoff is zero. If a nonroot's updated
 level is finite, the examination selects a valid parent, possibly the same one as before.

 At a reachable examination state, take a nonroot vertex with finite stored level `d`. Keep
 neighbor levels fixed during the local scan. Start at `d` with the pointer just past a prefix
 of the adjacency list whose candidates have all been rejected at `d`: none has level plus one
 equal to `d`. The pointer advances past failed candidates, increasing the trial level and
 restarting when the list is exhausted. It stops at a neighbor one level below the trial level
 or when the trial level exceeds the cutoff. A finished position is reachable, and every such
 position reached from this start gives the same clipped minimum-based update. Each neighbor's
 level plus one is at least `d`: this is an invariant of propagation, not an assumption of exact
 distances. Adjacency enumeration supplies finiteness; symmetry makes edges undirected.

 Sources: Even and Shiloach, "An On-Line Edge-Deletion Problem", J. ACM 28(1) (1981);
 Henzinger, Krinninger and Nanongkai, arXiv:1512.08148 and arXiv:1308.0776, §2.2;
 King, "Fully Dynamic Algorithms for Maintaining All-Pairs Shortest Paths and Transitive
 Closure in Digraphs", FOCS (1999). -/
public theorem bounded_depth_deletion_correct {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u)
    (loopless : ∀ v, ¬ graph.Edge v v) :
    (∃ initial : TreeState V, IsTree graph source depth initial) ∧
    ∀ (deleted : DirectedAdjacency V) (left right : V),
      graph.Edge left right → DeletesEdge graph deleted left right →
      ∀ initial : TreeState V, IsTree graph source depth initial →
      let start : Configuration V := ⟨initial, [left, right]⟩
      Acc (fun after before => Examine deleted source depth before after) start ∧
      (∀ current : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start current →
        ∃ final : Configuration V,
          Relation.ReflTransGen (Examine deleted source depth) current final ∧
          final.pending = [] ∧ IsTree deleted source depth final.tree) ∧
      (∀ final : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start final →
        final.pending = [] → IsTree deleted source depth final.tree) ∧
      (∀ current : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start current →
        current.tree.level source = 0 ∧
        (∀ vertex, initial.level vertex ≤ current.tree.level vertex ∧
          current.tree.level vertex ≤ boundedDistance deleted source depth vertex ∧
          (current.tree.level vertex = ⊤ ∨ current.tree.level vertex ≤ (depth : WithTop ℕ))) ∧
        ∀ vertex, vertex ≠ source →
          current.tree.level vertex ≤
            cutoff depth (neighborMinimum (deleted.adjacency vertex) current.tree.level) ∧
          ∀ distance index : ℕ, current.tree.level vertex = (distance : WithTop ℕ) →
            PrefixScanned (deleted.adjacency vertex) current.tree.level distance index →
            let scan := ScanStep (deleted.adjacency vertex) current.tree.level depth
            let finished := ScanFinished (deleted.adjacency vertex) current.tree.level depth
            (∃ position,
              Relation.ReflTransGen scan ⟨distance, index⟩ position ∧ finished position) ∧
            (∀ position, Relation.ReflTransGen scan ⟨distance, index⟩ position → finished position →
              cutoff depth position.level =
                updatedLevel deleted source depth current.tree.level vertex))
    := by
  constructor
  · exact initial_tree_exists graph source depth undirected
  · intro deleted left right _ hdelete initial hinitial
    let start : Configuration V := ⟨initial, [left, right]⟩
    have hsym := deleted_undirected graph deleted left right undirected hdelete
    have hloop : ∀ vertex, ¬ deleted.Edge vertex vertex :=
      fun vertex h => loopless vertex ((hdelete vertex vertex).mp h).1
    have hinvariant : ∀ current,
        Relation.ReflTransGen (Examine deleted source depth) start current →
        PropagationInvariant deleted source depth initial current :=
      propagation_reachable graph deleted source depth left right undirected loopless
        hdelete initial hinitial
    have hacc : ∀ current, Relation.ReflTransGen (Examine deleted source depth) start current →
        Acc (fun after before => Examine deleted source depth before after) current :=
      propagation_accessible deleted source depth initial start hinvariant
    have htree : ∀ current, Relation.ReflTransGen (Examine deleted source depth) start current →
        current.pending = [] → IsTree deleted source depth current.tree := by
      intro current hreach hqueue
      exact terminal_tree deleted source depth initial current hsym (hinvariant current hreach)
        (fun vertex => parents_reachable graph deleted source depth left right undirected hdelete
          initial hinitial current hreach vertex (by simp [hqueue]))
    refine ⟨hacc start .refl, ?_, htree, ?_⟩
    · intro current hreach
      obtain ⟨final, hfinal, hqueue⟩ := terminal_reachable deleted source depth initial start hloop
        hinvariant current (hacc current hreach) hreach
      exact ⟨final, hfinal, hqueue, htree final (hreach.trans hfinal) hqueue⟩
    · intro current hreach
      have hi := hinvariant current hreach
      refine ⟨hi.1, hi.2.1, ?_⟩
      intro vertex hv
      refine ⟨hi.2.2 vertex hv, ?_⟩
      intro distance index hlevel hprefix
      exact local_scan_correct deleted source depth current.tree.level vertex hv
        (hi.2.2 vertex hv) (hi.2.1 vertex).2.2 distance index hlevel hprefix

end Cslib.Algorithms.Lean.EvenShiloach
