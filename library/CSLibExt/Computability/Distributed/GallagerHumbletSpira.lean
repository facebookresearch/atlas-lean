/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Log
import CSLibExt.Algorithms.Lean.Graph.BottleneckPath

/-!
# Gallager–Humblet–Spira fragment invariants and progress

This is an atomic fragment model of the distributed minimum-spanning-tree algorithm of
Gallager, Humblet and Spira: testing an internal edge, absorption, and a mutual equal-level
merge are completed actions. Message exchanges implementing those actions are abstracted away.
Fragments are the connected components of the branch graph.

`ScheduledExecution` uses the computation events of an admissible message-passing execution
as a fair schedule of fragment actions. It requires a scheduled fragment to take an enabled
action, and allows it to idle when none is enabled. This is a scheduling abstraction, rather
than a definition of the message-level GHS implementation.

The existing minimum-outgoing-edge and minimum-spanning-tree predicates are used unchanged.

## Main results

* `invariants_and_progress_general`: on a finite connected graph with distinct edge weights
  there is a unique minimum spanning tree, every reachable state satisfies the fragment
  invariants and permits an absorption or a merge until it halts, and every fairly scheduled
  execution eventually stays halted with the minimum spanning tree as its branch graph.
* `invariants_and_progress`: the same statement with the additional hypothesis that the vertex
  type is nonempty, which connectivity already implies.

## Proof outline

* A minimum spanning tree exists because only finitely many trees lie in the graph. With
  distinct weights, every minimum spanning tree contains each minimum-weight outgoing edge of a
  vertex set, the cut property, a form of Property 1 of Gallager, Humblet and Spira: the tree
  path between the ends of the edge crosses the cut along a tree edge that is no heavier
  (`Cslib.Algorithms.Lean.MinimumSpanningTree.walkBottleneck_minimum_spanning_tree`), and
  distinct weights make it the same edge.
* Reachable states satisfy an invariant relative to every minimum spanning tree at once: the
  branch graph lies in it, a rejected edge is a nonbranch edge inside one fragment, levels are
  constant on fragments, and a level-`ℓ` fragment has at least `2 ^ ℓ` vertices. A join adds a
  minimum-weight outgoing edge of a fragment, which every minimum spanning tree contains. A
  merge unites two disjoint fragments of level `ℓ`, each with at least `2 ^ ℓ` vertices, into
  one of level `ℓ + 1`; an absorption keeps the higher of the two levels.
* In a state that has not halted, the lightest edge joining two fragments is a minimum-weight
  outgoing edge of both of them, so an absorption or a merge along it is enabled.
* Every action decreases the number of nonbranch edges plus the number of nonrejected edges, so
  a halted state is reachable and fairly scheduled executions halt. A halted branch graph is
  connected and lies in every minimum spanning tree, so it equals each of them, which also gives
  uniqueness.

## References

* [R. G. Gallager, P. A. Humblet and P. M. Spira, *A Distributed Algorithm for Minimum-Weight
  Spanning Trees* (§2 and §3)][gallager1983distributed]
-/

@[expose] public section

namespace Cslib.Distributed.GallagerHumbletSpira

open Cslib.Algorithms.Lean.MinimumSpanningTree
open Cslib.Distributed.AsyncMessagePassing

/-- Branch edges, rejected edges, and the fragment level recorded at each vertex. -/
structure State {V : Type*} (G : SimpleGraph V) where
  branch : SimpleGraph V
  rejected : Set G.edgeSet
  level : V → ℕ

/-- The fragment of `u` in state `s`: the vertices joined to `u` by a path of branch edges (its
connected component in the branch graph); a vertex with no branch edge is its own singleton
fragment. -/
def State.fragment {V : Type*} {G : SimpleGraph V} (s : State G) (u : V) : Set V :=
  {v | s.branch.Reachable u v}

/-- Initially every vertex is a level-zero singleton and every edge is basic. -/
def initial {V : Type*} (G : SimpleGraph V) : State G :=
  ⟨⊥, ∅, fun _ => 0⟩

/-- The fragment model halts when there is one fragment, hence no outgoing edge. -/
def State.Halted {V : Type*} {G : SimpleGraph V} (s : State G) : Prop :=
  s.branch.Connected

/-- While the model has not halted, an internal basic edge uv (both endpoints in one fragment,
neither a branch edge nor rejected) can be rejected after a same-fragment test. -/
def CanReject {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) (h : G.Adj u v) : Prop :=
  ¬s.Halted ∧ s.branch.Reachable u v ∧ ¬s.branch.Adj u v ∧
    (⟨s(u, v), h⟩ : G.edgeSet) ∉ s.rejected

/-- While the model has not halted, the edge uv, not rejected, is a minimum-weight outgoing edge
(for `w`) of u's fragment, and either u's level is below v's (u's fragment is absorbed into
v's), or the levels are equal and uv is also a minimum-weight outgoing edge of v's fragment (the
two fragments merge). -/
def CanJoin {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) (u v : V) (h : G.Adj u v) : Prop :=
  ¬s.Halted ∧ ¬s.branch.Reachable u v ∧
    (⟨s(u, v), h⟩ : G.edgeSet) ∉ s.rejected ∧
    IsMinimumOutgoingEdge w (s.fragment u) ⟨s(u, v), h⟩ ∧
    (s.level u < s.level v ∨
      s.level u = s.level v ∧
        IsMinimumOutgoingEdge w (s.fragment v) ⟨s(u, v), h⟩)

/-- Rejection changes only the status of the tested edge. -/
def reject {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) (h : G.Adj u v) : State G :=
  { s with rejected := insert ⟨s(u, v), h⟩ s.rejected }

/-- Add the connecting branch edge; equal levels increment, absorption keeps the higher level. -/
noncomputable def join {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) : State G := by
  classical
  exact {
    branch := s.branch ⊔ SimpleGraph.edge u v
    rejected := s.rejected
    level := fun x => if x ∈ s.fragment u ∪ s.fragment v then
      if s.level u = s.level v then s.level u + 1 else max (s.level u) (s.level v)
      else s.level x }

/-- One completed action initiated by the fragment containing the scheduled vertex. -/
def StepAt {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) (p : V) (t : State G) : Prop :=
  ∃ (u v : V) (h : G.Adj u v), p ∈ s.fragment u ∧
    ((CanReject s u v h ∧ t = reject s u v h) ∨
      (CanJoin w s u v h ∧ t = join s u v))

/-- Reachability is generated solely by the initial state and completed protocol actions. -/
def Reachable {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ p, StepAt w a p b) (initial G) s

/-- The state sequence starts at the initial state. At a computation event of p, the fragment of
p takes one enabled action, or the state stays unchanged if none is enabled; delivery events
leave the state unchanged. -/
def ScheduledExecution {V M : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ) (ss : ℕ → State G) (es : ℕ → Event V M) : Prop :=
  ss 0 = initial G ∧ ∀ k,
    ((es k).delivered = 0 →
      StepAt w (ss k) (es k).proc (ss (k + 1)) ∨
        ((¬∃ t, StepAt w (ss k) (es k).proc t) ∧ ss (k + 1) = ss k)) ∧
    ((es k).delivered ≠ 0 → ss (k + 1) = ss k)

/-- Cut property: with distinct weights, every minimum spanning tree contains the lightest edge
leaving a vertex set. The tree path between its ends crosses the cut along a tree edge that is
no heavier, which distinct weights make the same edge. -/
private lemma adj_of_min_cut {V : Type*} [Finite V] {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : Function.Injective w) {U : SimpleGraph V} (hU : IsMinimumSpanningTree w U)
    {S : Set V} {u v : V} (h : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S)
    (hmin : ∀ (a b : V) (hab : G.Adj a b), a ∈ S → b ∉ S →
      w ⟨s(u, v), h⟩ ≤ w ⟨s(a, b), hab⟩) :
    U.Adj u v := by
  obtain ⟨hUG, hUT, -⟩ := isMinimumSpanningTree_iff.mp hU
  obtain ⟨p, hp⟩ := hUT.connected.exists_isPath u v
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hd, hx, hy⟩ := p.exists_boundary_dart S hu hv
  have hb := walkBottleneck_minimum_spanning_tree hU hp (.cons h .nil)
  rw [walkBottleneck_cons, walkBottleneck_nil, sup_bot_eq] at hb
  have hle := (walkBottleneck_le_iff w p _).mp hb s(x, y)
    (SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd)
  rw [show edgeWeight w s(x, y) = w ⟨s(x, y), hUG hxy⟩ from edgeWeight_apply w ⟨_, hUG hxy⟩,
    show edgeWeight w s(u, v) = w ⟨s(u, v), h⟩ from edgeWeight_apply w ⟨_, h⟩] at hle
  have heq : s(u, v) = s(x, y) :=
    congrArg Subtype.val (hw (le_antisymm (hmin x y (hUG hxy) hx hy) hle))
  rw [← SimpleGraph.mem_edgeSet, heq]
  exact hxy

private lemma adj_of_isMinimumOutgoingEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : G.edgeSet → ℝ} (hw : Function.Injective w) {U : SimpleGraph V}
    (hU : IsMinimumSpanningTree w U) {S : Set V} {u v : V} (h : G.Adj u v)
    (he : IsMinimumOutgoingEdge w S ⟨s(u, v), h⟩) : U.Adj u v := by
  obtain ⟨-, hcut, hmin⟩ := (isMinimumOutgoingEdge_mk_iff h).mp he
  rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact adj_of_min_cut hw hU h hu hv hmin
  · have hs : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    exact (adj_of_min_cut hw hU h.symm hv hu fun a b hab ha hb ↦ hs ▸ hmin a b hab ha hb).symm

/-- A minimum spanning tree exists: only finitely many trees lie in `G`, and at least one does. -/
private lemma exists_isMinimumSpanningTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ) (hG : G.Connected) : ∃ T : SimpleGraph V, IsMinimumSpanningTree w T := by
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_isTree_le
  obtain ⟨T, ⟨hTG, hT⟩, hmin⟩ := Set.exists_min_image {H : SimpleGraph V | H ≤ G ∧ H.IsTree}
    (fun H ↦ ∑ e ∈ (Set.toFinite H.edgeSet).toFinset,
      Function.extend Subtype.val w (fun _ ↦ 0) e)
    (Set.toFinite _) ⟨T₀, hT₀G, hT₀⟩
  exact ⟨T, isMinimumSpanningTree_iff.mpr ⟨hTG, hT, fun H hHG hH ↦ hmin H ⟨hHG, hH⟩⟩⟩

private lemma reachable_sup_edge_iff {V : Type*} {B : SimpleGraph V} {u v a b : V} :
    (B ⊔ SimpleGraph.edge u v).Reachable a b ↔
      B.Reachable a b ∨ B.Reachable a u ∧ B.Reachable v b ∨
        B.Reachable a v ∧ B.Reachable u b := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl SimpleGraph.Reachable.rfl
    | @tail c d _ hcd ih =>
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hcd
      rcases hcd with hcd | ⟨⟨hc, hd⟩ | ⟨hc, hd⟩, -⟩
      · rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (h.trans hcd.reachable)
        · exact Or.inr (Or.inl ⟨h₁, h₂.trans hcd.reachable⟩)
        · exact Or.inr (Or.inr ⟨h₁, h₂.trans hcd.reachable⟩)
      · subst hc hd
        rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, -⟩
        · exact Or.inr (Or.inl ⟨h, SimpleGraph.Reachable.rfl⟩)
        · exact Or.inl (h₁.trans h₂.symm)
        · exact Or.inl h₁
      · subst hc hd
        rcases ih with h | ⟨h₁, -⟩ | ⟨h₁, h₂⟩
        · exact Or.inr (Or.inr ⟨h, SimpleGraph.Reachable.rfl⟩)
        · exact Or.inl h₁
        · exact Or.inl (h₁.trans h₂.symm)
  · have huv : (B ⊔ SimpleGraph.edge u v).Reachable u v := by
      by_cases h : u = v
      · subst h
        exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.edge_adj, h])
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h.mono le_sup_left
    · exact (h₁.mono le_sup_left).trans (huv.trans (h₂.mono le_sup_left))
    · exact (h₁.mono le_sup_left).trans (huv.symm.trans (h₂.mono le_sup_left))

private lemma fragment_join_of_mem {V : Type*} {G : SimpleGraph V} {s : State G} {u v x : V}
    (hx : x ∈ s.fragment u ∪ s.fragment v) :
    (join s u v).fragment x = s.fragment u ∪ s.fragment v := by
  ext y
  change (s.branch ⊔ SimpleGraph.edge u v).Reachable x y ↔
    s.branch.Reachable u y ∨ s.branch.Reachable v y
  change s.branch.Reachable u x ∨ s.branch.Reachable v x at hx
  rw [reachable_sup_edge_iff]
  rcases hx with hx | hx
  · constructor
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      · exact Or.inl (hx.trans h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inl (hx.symm.trans h)
      · exact Or.inr (Or.inl ⟨hx.symm, h⟩)
  · constructor
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      · exact Or.inr (hx.trans h)
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr ⟨hx.symm, h⟩)
      · exact Or.inl (hx.symm.trans h)

private lemma fragment_join_of_notMem {V : Type*} {G : SimpleGraph V} {s : State G}
    {u v x : V} (hx : x ∉ s.fragment u ∪ s.fragment v) :
    (join s u v).fragment x = s.fragment x := by
  ext y
  change (s.branch ⊔ SimpleGraph.edge u v).Reachable x y ↔ s.branch.Reachable x y
  change ¬(s.branch.Reachable u x ∨ s.branch.Reachable v x) at hx
  rw [reachable_sup_edge_iff]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd (Or.inl h.symm) hx
    · exact absurd (Or.inr h.symm) hx
  · exact Or.inl

private lemma level_join_of_lt {V : Type*} {G : SimpleGraph V} {s : State G} {u v x : V}
    (hx : x ∈ s.fragment u ∪ s.fragment v) (h : s.level u < s.level v) :
    (join s u v).level x = s.level v := by
  unfold join
  dsimp only
  rw [ite_eq_left hx, ite_eq_right h.ne, max_eq_right h.le]

private lemma level_join_of_eq {V : Type*} {G : SimpleGraph V} {s : State G} {u v x : V}
    (hx : x ∈ s.fragment u ∪ s.fragment v) (h : s.level u = s.level v) :
    (join s u v).level x = s.level u + 1 := by
  unfold join
  dsimp only
  rw [ite_eq_left hx, ite_eq_left h]

private lemma level_join_of_notMem {V : Type*} {G : SimpleGraph V} {s : State G} {u v x : V}
    (hx : x ∉ s.fragment u ∪ s.fragment v) : (join s u v).level x = s.level x := by
  unfold join
  dsimp only
  rw [ite_eq_right hx]

private lemma level_join_eq {V : Type*} {G : SimpleGraph V} {s : State G} {u v x y : V}
    (hx : x ∈ s.fragment u ∪ s.fragment v) (hy : y ∈ s.fragment u ∪ s.fragment v) :
    (join s u v).level x = (join s u v).level y := by
  unfold join
  dsimp only
  rw [ite_eq_left hx, ite_eq_left hy]

/-- The invariant of reachable states, for every minimum spanning tree at once. -/
private structure Invariant {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) : Prop where
  le : ∀ U : SimpleGraph V, IsMinimumSpanningTree w U → s.branch ≤ U
  rejected : ∀ (u v : V) (h : G.Adj u v), (⟨s(u, v), h⟩ : G.edgeSet) ∈ s.rejected →
    s.branch.Reachable u v ∧ ¬s.branch.Adj u v
  level_eq : ∀ u v : V, v ∈ s.fragment u → s.level v = s.level u
  card_le : ∀ u : V, 2 ^ s.level u ≤ (s.fragment u).ncard

private lemma invariant_initial {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ) :
    Invariant w (initial G) where
  le _ _ := bot_le
  rejected _ _ _ hr := absurd hr (Set.notMem_empty _)
  level_eq _ _ _ := rfl
  card_le u := by
    have : (initial G).fragment u = {u} := by
      ext v
      exact SimpleGraph.reachable_bot.trans eq_comm
    rw [this, Set.ncard_singleton]
    exact le_rfl

private lemma invariant_reject {V : Type*} [Finite V] {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    {s : State G} (hs : Invariant w s) {u v : V} {h : G.Adj u v} (hc : CanReject s u v h) :
    Invariant w (reject s u v h) where
  le := hs.le
  rejected a b hab hr := by
    rcases Set.mem_insert_iff.mp hr with hr | hr
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hr) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hc.2.1, hc.2.2.1⟩
      · exact ⟨hc.2.1.symm, fun h' ↦ hc.2.2.1 h'.symm⟩
    · exact hs.rejected a b hab hr
  level_eq := hs.level_eq
  card_le := hs.card_le

private lemma invariant_join {V : Type*} [Finite V] {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : Function.Injective w) {s : State G} (hs : Invariant w s) {u v : V} {h : G.Adj u v}
    (hc : CanJoin w s u v h) : Invariant w (join s u v) where
  le U hU := sup_le (hs.le U hU) ((SimpleGraph.edge_le_iff U).mpr
    (Or.inr (adj_of_isMinimumOutgoingEdge hw hU h hc.2.2.2.1)))
  rejected a b hab hr := by
    obtain ⟨hr₁, hr₂⟩ := hs.rejected a b hab hr
    refine ⟨hr₁.mono le_sup_left, ?_⟩
    change ¬(s.branch ⊔ SimpleGraph.edge u v).Adj a b
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    rintro (h' | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
    · exact hr₂ h'
    · exact hc.2.1 hr₁
    · exact hc.2.1 hr₁.symm
  level_eq x y hy := by
    by_cases hx : x ∈ s.fragment u ∪ s.fragment v
    · rw [fragment_join_of_mem hx] at hy
      exact level_join_eq hy hx
    · rw [fragment_join_of_notMem hx] at hy
      have hy' : y ∉ s.fragment u ∪ s.fragment v := by
        rintro (h' | h')
        · exact hx (Or.inl (h'.trans hy.symm))
        · exact hx (Or.inr (h'.trans hy.symm))
      rw [level_join_of_notMem hx, level_join_of_notMem hy']
      exact hs.level_eq x y hy
  card_le x := by
    by_cases hx : x ∈ s.fragment u ∪ s.fragment v
    · have hdisj : Disjoint (s.fragment u) (s.fragment v) :=
        Set.disjoint_left.mpr fun y hu hv ↦ hc.2.1 (hu.trans hv.symm)
      rw [fragment_join_of_mem hx, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      rcases hc.2.2.2.2 with hlt | ⟨heq, -⟩
      · rw [level_join_of_lt hx hlt]
        exact (hs.card_le v).trans (Nat.le_add_left _ _)
      · have h₁ := hs.card_le u
        have h₂ := hs.card_le v
        rw [← heq] at h₂
        rw [level_join_of_eq hx heq, pow_succ, mul_two]
        exact Nat.add_le_add h₁ h₂
    · rw [fragment_join_of_notMem hx, level_join_of_notMem hx]
      exact hs.card_le x

private lemma invariant_of_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : G.edgeSet → ℝ} (hw : Function.Injective w) {s : State G} (hs : Reachable w s) :
    Invariant w s := by
  induction hs with
  | refl => exact invariant_initial w
  | tail _ hst ih =>
    obtain ⟨p, u, v, h, -, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ := hst
    · exact invariant_reject ih hc
    · exact invariant_join hw ih hc

/-- Progress: the lightest edge between two fragments can be joined. -/
private lemma exists_canJoin {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (hG : G.Connected) {s : State G}
    (hrej : ∀ (u v : V) (h : G.Adj u v), (⟨s(u, v), h⟩ : G.edgeSet) ∈ s.rejected →
      s.branch.Reachable u v)
    (hs : ¬s.Halted) : ∃ (u v : V) (h : G.Adj u v), CanJoin w s u v h := by
  have hex : {q : V × V | G.Adj q.1 q.2 ∧ ¬s.branch.Reachable q.1 q.2}.Nonempty := by
    have : Nonempty V := hG.nonempty
    obtain ⟨x, y, hxy⟩ : ∃ x y, ¬s.branch.Reachable x y := by
      by_contra hcon
      exact hs ⟨fun x y ↦ by_contra fun h ↦ hcon ⟨x, y, h⟩⟩
    obtain ⟨p⟩ := hG.preconnected x y
    obtain ⟨⟨⟨a, b⟩, hab⟩, -, ha, hb⟩ :=
      p.exists_boundary_dart (s.fragment x) (SimpleGraph.Reachable.refl x) hxy
    exact ⟨(a, b), hab, fun h ↦ hb (ha.trans h)⟩
  obtain ⟨⟨a, b⟩, ⟨hab, hnr⟩, hmin⟩ := Set.exists_min_image _
    (fun q : V × V ↦ edgeWeight w s(q.1, q.2)) (Set.toFinite _) hex
  have hmoe (x : V)
      (hx : a ∈ s.fragment x ∧ b ∉ s.fragment x ∨ a ∉ s.fragment x ∧ b ∈ s.fragment x) :
      IsMinimumOutgoingEdge w (s.fragment x) ⟨s(a, b), hab⟩ := by
    refine (isMinimumOutgoingEdge_mk_iff hab).mpr ⟨hG, hx, fun c d hcd hc hd ↦ ?_⟩
    have := hmin (c, d) ⟨hcd, fun h ↦ hd (hc.trans h)⟩
    rwa [show edgeWeight w s(a, b) = w ⟨s(a, b), hab⟩ from edgeWeight_apply w ⟨_, hab⟩,
      show edgeWeight w s(c, d) = w ⟨s(c, d), hcd⟩ from edgeWeight_apply w ⟨_, hcd⟩] at this
  have hnrej : (⟨s(a, b), hab⟩ : G.edgeSet) ∉ s.rejected := fun h ↦ hnr (hrej a b hab h)
  have hA := hmoe a (Or.inl ⟨SimpleGraph.Reachable.refl a, hnr⟩)
  have hB := hmoe b (Or.inr ⟨fun h ↦ hnr h.symm, SimpleGraph.Reachable.refl b⟩)
  rcases lt_trichotomy (s.level a) (s.level b) with hlt | heq | hgt
  · exact ⟨a, b, hab, hs, hnr, hnrej, hA, Or.inl hlt⟩
  · exact ⟨a, b, hab, hs, hnr, hnrej, hA, Or.inr ⟨heq, hB⟩⟩
  · have he : (⟨s(b, a), hab.symm⟩ : G.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
    refine ⟨b, a, hab.symm, hs, fun h ↦ hnr h.symm, ?_, ?_, Or.inl hgt⟩
    · rw [he]
      exact hnrej
    · rw [he]
      exact hB

/-- The number of edges of `G` that are not branch edges plus the number of edges of `G` that
are not rejected; every action decreases it. -/
private noncomputable def potential {V : Type*} {G : SimpleGraph V} (s : State G) : ℕ :=
  {e : G.edgeSet | e.val ∉ s.branch.edgeSet}.ncard + s.rejectedᶜ.ncard

private lemma potential_lt {V : Type*} [Finite V] {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    {s t : State G} {p : V} (h : StepAt w s p t) : potential t < potential s := by
  obtain ⟨u, v, huv, -, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ := h
  · have hlt : (reject s u v huv).rejectedᶜ ⊂ s.rejectedᶜ :=
      (Set.ssubset_iff_of_subset (Set.compl_subset_compl.mpr (Set.subset_insert _ _))).mpr
        ⟨⟨s(u, v), huv⟩, hc.2.2.2, fun h ↦ h (Set.mem_insert _ _)⟩
    exact Nat.add_lt_add_left (Set.ncard_lt_ncard hlt (Set.toFinite _)) _
  · have hsub : {e : G.edgeSet | e.val ∉ (join s u v).branch.edgeSet} ⊆
        {e : G.edgeSet | e.val ∉ s.branch.edgeSet} := fun e he he' ↦
      he (SimpleGraph.edgeSet_mono le_sup_left he')
    have hlt : {e : G.edgeSet | e.val ∉ (join s u v).branch.edgeSet} ⊂
        {e : G.edgeSet | e.val ∉ s.branch.edgeSet} := by
      refine (Set.ssubset_iff_of_subset hsub).mpr ⟨⟨s(u, v), huv⟩, ?_, ?_⟩
      · exact fun h ↦ hc.2.1 (SimpleGraph.Adj.reachable h)
      · exact fun h ↦ h ((SimpleGraph.sup_adj _ _ _ _).mpr
          (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)))
    exact Nat.add_lt_add_right (Set.ncard_lt_ncard hlt (Set.toFinite _)) _

private lemma not_halted_of_stepAt {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : G.edgeSet → ℝ} {s t : State G} {p : V} (h : StepAt w s p t) : ¬s.Halted := by
  obtain ⟨u, v, huv, -, ⟨hc, -⟩ | ⟨hc, -⟩⟩ := h
  · exact hc.1
  · exact hc.1

private lemma exists_halted {V : Type*} [Finite V] {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : Function.Injective w) (hG : G.Connected) {s : State G} (hs : Reachable w s) :
    ∃ t : State G, Relation.ReflTransGen (fun a b ↦ ∃ p, StepAt w a p b) s t ∧ t.Halted := by
  obtain ⟨n, hn⟩ : ∃ n, potential s = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hh : s.Halted
    · exact ⟨s, Relation.ReflTransGen.refl, hh⟩
    · obtain ⟨u, v, h, hc⟩ := exists_canJoin w hG
        (fun a b hab hr ↦ ((invariant_of_reachable hw hs).rejected a b hab hr).1) hh
      have hstep : StepAt w s u (join s u v) :=
        ⟨u, v, h, SimpleGraph.Reachable.refl u, Or.inr ⟨hc, rfl⟩⟩
      obtain ⟨t, hrt, ht⟩ := ih _ (hn ▸ potential_lt hstep)
        (Relation.ReflTransGen.tail hs ⟨u, hstep⟩) rfl
      exact ⟨t, Relation.ReflTransGen.head ⟨u, hstep⟩ hrt, ht⟩

private lemma isTree_induce_fragment {V : Type*} {G : SimpleGraph V} {s : State G}
    (h : s.branch.IsAcyclic) (u : V) : (s.branch.induce (s.fragment u)).IsTree := by
  have hF : s.fragment u = (s.branch.connectedComponentMk u).supp := by
    ext v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  rw [hF]
  exact ⟨(SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).prop, h.induce _⟩

/-- A fair schedule of atomic actions reaches a halted state and then stays there. -/
private lemma eventually_halted {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : G.edgeSet → ℝ} (hw : Function.Injective w) (hG : G.Connected) {M : Type*}
    {ss : ℕ → State G} {es : ℕ → Event V M}
    (hfair : ∀ (i : V) (k : ℕ), ∃ j, k ≤ j ∧ (es j).proc = i ∧ (es j).delivered = 0)
    (hsch : ScheduledExecution w ss es) :
    ∃ N : ℕ, Reachable w (ss N) ∧ (ss N).Halted ∧ ∀ k : ℕ, N ≤ k → ss k = ss N := by
  obtain ⟨h0, hstep⟩ := hsch
  have htrans (k : ℕ) : ss (k + 1) = ss k ∨ ∃ p, StepAt w (ss k) p (ss (k + 1)) := by
    by_cases hd : (es k).delivered = 0
    · rcases (hstep k).1 hd with h | ⟨-, h⟩
      · exact Or.inr ⟨_, h⟩
      · exact Or.inl h
    · exact Or.inl ((hstep k).2 hd)
  have hreach (k : ℕ) : Reachable w (ss k) := by
    induction k with
    | zero =>
      rw [h0]
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      rcases htrans k with h | h
      · rw [h]
        exact ih
      · exact Relation.ReflTransGen.tail ih h
  have hmono (k j : ℕ) (hkj : k ≤ j) : ss j = ss k ∨ potential (ss j) < potential (ss k) := by
    induction j, hkj using Nat.le_induction with
    | base => exact Or.inl rfl
    | succ j _ ih =>
      rcases htrans j with h | ⟨p, hp⟩
      · rw [h]
        exact ih
      · right
        rcases ih with h' | h'
        · rw [← h']
          exact potential_lt hp
        · exact (potential_lt hp).trans h'
  have hdec (k : ℕ) (hk : ¬(ss k).Halted) : ∃ j, potential (ss j) < potential (ss k) := by
    obtain ⟨u, v, h, hc⟩ := exists_canJoin w hG
      (fun a b hab hr ↦ ((invariant_of_reachable hw (hreach k)).rejected a b hab hr).1) hk
    obtain ⟨j, hkj, hproc, hdel⟩ := hfair u k
    rcases hmono k j hkj with heq | hlt
    · refine ⟨j + 1, ?_⟩
      rcases (hstep j).1 hdel with hst | ⟨hno, -⟩
      · rw [← heq]
        exact potential_lt hst
      · refine absurd ?_ hno
        rw [heq, hproc]
        exact ⟨join (ss k) u v, u, v, h, SimpleGraph.Reachable.refl u, Or.inr ⟨hc, rfl⟩⟩
    · exact ⟨j, hlt⟩
  classical
  have hex : ∃ n, ∃ k, potential (ss k) = n := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hhalt : (ss N).Halted := by
    by_contra hnh
    obtain ⟨j, hj⟩ := hdec N hnh
    exact absurd (Nat.find_min' hex ⟨j, rfl⟩) (not_le.mpr (hN ▸ hj))
  refine ⟨N, hreach N, hhalt, fun k hk ↦ ?_⟩
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rcases htrans k with h | ⟨p, hp⟩
    · rw [h, ih]
    · exact absurd (ih ▸ hhalt) (not_halted_of_stepAt hp)

/-- **GHS fragment invariants, progress, and completion on every connected graph.** On a finite
connected graph, which is nonempty by connectedness, with distinct real weights on its actual
unordered edges, there is a unique minimum spanning tree `T`. Every reachable state satisfies
the following. Its branch graph lies in `T` and is acyclic; each fragment induces a tree in the
branch graph; each rejected edge joins two vertices of one fragment, is not a branch edge, and
is a minimum-weight outgoing edge of no fragment; levels are constant on fragments; a vertex
of level `ℓ` lies in a fragment of at least `2 ^ ℓ` vertices; and
`ℓ ≤ Nat.log 2 (Fintype.card V)`. If the state has not halted, some edge of the graph permits an
absorption or a mutual equal-level merge along a minimum-weight outgoing edge (`CanJoin`). If
it has halted, its branch graph is `T`. Finitely many protocol actions, possibly none, lead
from it to a halted state whose branch graph is `T`.

For every protocol of an asynchronous message-passing system whose processes are the vertices,
on any network, and every admissible execution of it, every sequence of states scheduled by the
events of that execution (`ScheduledExecution`) is, from some index on, halted with branch
graph `T`.

Source: derived here, for the algorithm of
[R. G. Gallager, P. A. Humblet and P. M. Spira, *A Distributed Algorithm for Minimum-Weight
Spanning Trees* (§2 and §3)][gallager1983distributed]. The source proves a form of the cut
property (Property 1) and the uniqueness of the minimum spanning tree (Property 2) and argues
the level bound and the absence of deadlock for its message-level algorithm; the atomic
fragment model, its invariants and the halting of its fairly scheduled executions are derived
here. -/
theorem invariants_and_progress_general {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hG : G.Connected)
    (hdistinct : Function.Injective w) :
    ∃ T : SimpleGraph V, IsMinimumSpanningTree w T ∧
      (∀ U : SimpleGraph V, IsMinimumSpanningTree w U → U = T) ∧
      (∀ s : State G, Reachable w s →
        s.branch ≤ T ∧ s.branch.IsAcyclic ∧
        (∀ u : V, (s.branch.induce (s.fragment u)).IsTree) ∧
        (∀ (u v : V) (h : G.Adj u v),
          (⟨s(u, v), h⟩ : G.edgeSet) ∈ s.rejected →
            s.branch.Reachable u v ∧ ¬s.branch.Adj u v ∧
              ∀ x : V, ¬IsMinimumOutgoingEdge w (s.fragment x) ⟨s(u, v), h⟩) ∧
        (∀ u v : V, v ∈ s.fragment u → s.level v = s.level u) ∧
        (∀ u : V, 2 ^ s.level u ≤ (s.fragment u).ncard) ∧
        (∀ u : V, s.level u ≤ Nat.log 2 (Fintype.card V)) ∧
        (¬s.Halted → ∃ (u v : V) (h : G.Adj u v), CanJoin w s u v h) ∧
        (s.Halted → s.branch = T) ∧
        (∃ t : State G,
          Relation.ReflTransGen (fun a b => ∃ p, StepAt w a p b) s t ∧
            t.Halted ∧ t.branch = T)) ∧
      (∀ (Q M : Type) [DecidableEq M] (D : Digraph V) (π : Protocol D Q M)
        (Cs : ℕ → Config V Q M) (es : ℕ → Event V M) (ss : ℕ → State G),
        π.IsAdmissible Cs es → ScheduledExecution w ss es →
          ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ss k).Halted ∧ (ss k).branch = T) := by
  obtain ⟨T, hT⟩ := exists_isMinimumSpanningTree w hG
  have hTtree : T.IsTree := (isMinimumSpanningTree_iff.mp hT).2.1
  -- A halted reachable branch graph is connected and lies in every minimum spanning tree.
  have hbranch {s : State G} (hs : Reachable w s) (hh : s.Halted) {U : SimpleGraph V}
      (hU : IsMinimumSpanningTree w U) : s.branch = U :=
    (SimpleGraph.isTree_iff_minimal_connected.mp (isMinimumSpanningTree_iff.mp hU).2.1).eq_of_le
      hh ((invariant_of_reachable hdistinct hs).le U hU)
  refine ⟨T, hT, fun U hU ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · obtain ⟨t, ht, hh⟩ := exists_halted hdistinct hG (s := initial G) Relation.ReflTransGen.refl
    rw [← hbranch ht hh hU, hbranch ht hh hT]
  · have I := invariant_of_reachable hdistinct hs
    have hacyc : s.branch.IsAcyclic := hTtree.isAcyclic.anti (I.le T hT)
    refine ⟨I.le T hT, hacyc, isTree_induce_fragment hacyc, fun u v h hr ↦ ?_, I.level_eq,
      I.card_le, fun u ↦ ?_, exists_canJoin w hG fun a b hab hr ↦ (I.rejected a b hab hr).1,
      fun hh ↦ hbranch hs hh hT, ?_⟩
    · obtain ⟨h₁, h₂⟩ := I.rejected u v h hr
      refine ⟨h₁, h₂, fun x hx ↦ ?_⟩
      obtain ⟨-, hcut, -⟩ := (isMinimumOutgoingEdge_mk_iff h).mp hx
      rcases hcut with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hu.trans h₁)
      · exact hu (hv.trans h₁.symm)
    · refine Nat.le_log_of_pow_le one_lt_two ((I.card_le u).trans ?_)
      rw [← Nat.card_eq_fintype_card]
      exact Set.ncard_le_card _
    · obtain ⟨t, hst, hh⟩ := exists_halted hdistinct hG hs
      exact ⟨t, hst, hh, hbranch (Relation.ReflTransGen.trans hs hst) hh hT⟩
  · intro Q M _ D π Cs es ss hadm hsch
    obtain ⟨N, hr, hh, hN⟩ := eventually_halted hdistinct hG
      (fun i k ↦ Filter.frequently_atTop.mp (hadm.isLossyAdmissible.2 i) k) hsch
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [hN k hk]
    exact ⟨hh, hbranch hr hh hT⟩

/-- **GHS fragment invariants, progress, and completion.** On a finite nonempty connected
graph with distinct real weights on its actual unordered edges, there is a unique minimum
spanning tree. Every reachable branch graph lies in that tree and is acyclic; its fragments
induce trees, rejected edges are internal nonbranch chords and are not minimum outgoing
edges of any current fragment, and levels are constant on fragments. A level-`ℓ` fragment
has at least `2 ^ ℓ` vertices, and `ℓ ≤ Nat.log 2 (Fintype.card V)` explicitly.

Every non-halted reachable state permits an absorption or mutual equal-level merge along a
minimum outgoing edge. From every reachable state a halted state is reachable. Every atomic
fragment execution scheduled by the computation events of an admissible asynchronous
execution eventually stays halted with its branch graph equal to the unique MST. Admissibility
ensures each vertex is scheduled infinitely often; the atomic scheduling rule is stated in
`ScheduledExecution`, without assuming progress or termination. The singleton graph is
initially halted. This theorem concerns completed fragment actions, not a refinement proof
for the message-level implementation.

Source: Robert G. Gallager, Pierre A. Humblet, and Philip M. Spira,
*A Distributed Algorithm for Minimum-Weight Spanning Trees*, ACM Transactions on Programming
Languages and Systems 5(1), 66–77 (1983), §2 (fragments, merging and absorption) and §3
(derived here: the eventual halting of scheduled atomic executions). -/
@[nolint unusedArguments] -- `[Nonempty V]` is in the wanted statement; `hG` implies it
theorem invariants_and_progress {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hG : G.Connected)
    (hdistinct : Function.Injective w) :
    ∃ T : SimpleGraph V, IsMinimumSpanningTree w T ∧
      (∀ U : SimpleGraph V, IsMinimumSpanningTree w U → U = T) ∧
      (∀ s : State G, Reachable w s →
        s.branch ≤ T ∧ s.branch.IsAcyclic ∧
        (∀ u : V, (s.branch.induce (s.fragment u)).IsTree) ∧
        (∀ (u v : V) (h : G.Adj u v),
          (⟨s(u, v), h⟩ : G.edgeSet) ∈ s.rejected →
            s.branch.Reachable u v ∧ ¬s.branch.Adj u v ∧
              ∀ x : V, ¬IsMinimumOutgoingEdge w (s.fragment x) ⟨s(u, v), h⟩) ∧
        (∀ u v : V, v ∈ s.fragment u → s.level v = s.level u) ∧
        (∀ u : V, 2 ^ s.level u ≤ (s.fragment u).ncard) ∧
        (∀ u : V, s.level u ≤ Nat.log 2 (Fintype.card V)) ∧
        (¬s.Halted → ∃ (u v : V) (h : G.Adj u v), CanJoin w s u v h) ∧
        (s.Halted → s.branch = T) ∧
        (∃ t : State G,
          Relation.ReflTransGen (fun a b => ∃ p, StepAt w a p b) s t ∧
            t.Halted ∧ t.branch = T)) ∧
      (∀ (Q M : Type) [DecidableEq M] (D : Digraph V) (π : Protocol D Q M)
        (Cs : ℕ → Config V Q M) (es : ℕ → Event V M) (ss : ℕ → State G),
        π.IsAdmissible Cs es → ScheduledExecution w ss es →
          ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ss k).Halted ∧ (ss k).branch = T) :=
  invariants_and_progress_general G w hG hdistinct

end Cslib.Distributed.GallagerHumbletSpira
