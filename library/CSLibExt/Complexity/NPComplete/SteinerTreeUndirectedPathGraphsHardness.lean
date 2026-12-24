/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphsDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to unit-weight Steiner tree on undirected path graphs

`satDec_polyManyOneRed_steinerTreeUndirectedPathGraphs` reduces SAT to STEINER TREE IN GRAPHS with
unit weights on undirected path graphs. SAT reduces to EXACT COVER BY 3-SETS
(`ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`), and this module reduces that problem
further. The construction is derived here.

Let the universe have `3 q` elements and let there be `m` sets. The graph is the intersection graph
of paths (`route`) in a tree with a centre. A leaf for every element hangs at the centre. Every set
has a tooth and a hub at the centre, and two more teeth at the hub. The terminals are one-node
paths, one at each leaf, one at each tooth and two at the centre. A set has five other paths. Two
bars join its first tooth to its hub and its other two teeth to each other. Three picks join the
leaves of its members to its three teeth.

* The two bars connect the teeth of a set to the centre, and so do its three picks, which also reach
  the leaves of its members (`feasible_of_cover`).
* A connected vertex set that contains the terminals has at least two of the five paths of every
  set, and at least three if it has a pick of that set (`cover_of_feasible`).

A tree on the terminals and `2 m + q` more vertices has `4 q + 5 m + 1` edges. With this budget, at
most `q` sets have a pick in a solution, and their members are all `3 q` elements. This is an exact
cover (`exactCover_iff`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs

open SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)
open ExactCoverBy3Sets (ExactCoverBy3SetsFeasible)

/-! ### Trees and connected vertex sets -/

/-- If every vertex of `P` other than `o` has a neighbour in `P` of smaller rank `d`, then every
vertex of `P` is joined to `o`. -/
private theorem reachable_of_descent {V : Type*} {H : SimpleGraph V} {P : V → Prop} {o : V}
    (d : V → ℕ) (step : ∀ v, P v → v ≠ o → ∃ w, P w ∧ H.Adj v w ∧ d w < d v) :
    ∀ v, P v → H.Reachable v o := by
  intro v
  induction h : d v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    intro hv
    by_cases hvo : v = o
    · exact hvo ▸ .refl _
    · obtain ⟨w, hw, ha, hlt⟩ := step v hv hvo
      exact ha.reachable.trans (ih _ (h ▸ hlt) w rfl hw)

/-- Joining every node but `o` to a parent of smaller rank `d` gives a tree. -/
private theorem isTree_of_parent {N : ℕ} (up : Fin N → Fin N) (o : Fin N) (d : Fin N → ℕ)
    (hd : ∀ v, v ≠ o → d (up v) < d v) :
    (SimpleGraph.fromRel fun v w => v ≠ o ∧ w = up v).IsTree := by
  classical
  set T := SimpleGraph.fromRel fun v w : Fin N => v ≠ o ∧ w = up v
  have reach := reachable_of_descent (H := T) (P := fun _ => True) (o := o) d fun v _ hv =>
    ⟨up v, trivial, (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => (hd v hv).ne' (congrArg d h), .inl ⟨hv, rfl⟩⟩, hd v hv⟩
  have conn : T.Connected :=
    { preconnected := fun u v => (reach u trivial).trans (reach v trivial).symm
      nonempty := ⟨o⟩ }
  have sub : T.edgeSet ⊆ ((Finset.univ.erase o).image fun v => s(v, up v) : Finset _) := by
    intro x
    induction x using Sym2.ind with
    | _ u v =>
      intro h
      obtain ⟨_, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (T.mem_edgeSet.mp h)
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [hu]))
      · rw [Sym2.eq_swap]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [hv]))
  have small := (Set.ncard_le_ncard sub).trans_eq (Set.ncard_coe_finset _) |>.trans
    Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin,
    ← Nat.card_coe_set_eq] at small
  have pos := o.pos
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_fin]
  omega

/-- A unit edge between `a` and `b` is listed in `L`. -/
private abbrev Joined (L : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Prop := (a, b, 1) ∈ L ∨ (b, a, 1) ∈ L

private theorem graph_adj {i : SteinerTreeInstance} {T : List (ℕ × ℕ × ℕ)}
    (unit : ∀ e ∈ T, e.2.2 = 1) {a b : Fin i.1} :
    (SteinerTree.Graph i T).Adj a b ↔ a ≠ b ∧ Joined T a b := by
  have pull (u v : ℕ) : (u, v) ∈ T.map (fun e => (e.1, e.2.1)) ↔ (u, v, 1) ∈ T := by
    refine ⟨fun h => ?_, fun h => List.mem_map.mpr ⟨_, h, rfl⟩⟩
    obtain ⟨⟨x, y, w⟩, he, hxy⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    obtain rfl : w = 1 := unit _ he
    exact he
  simp only [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, pull]

private theorem sum_unit {T : List (ℕ × ℕ × ℕ)} (unit : ∀ e ∈ T, e.2.2 = 1) :
    (T.map fun e => e.2.2).sum = T.length := by
  have := List.sum_eq_length_nsmul (T.map fun e => e.2.2) 1 fun w hw => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact unit e he
  simpa using this

/-- If `0` is a terminal, the vertices that a solution joins to `0` include all terminals, there are
at most `K + 1` of them, and an edge of the graph crosses every partition of them into two nonempty
parts. -/
private theorem exists_connected {i : SteinerTreeInstance} (unit : ∀ e ∈ i.2.1, e.2.2 = 1)
    (root : 0 ∈ i.2.2.1) (h : SteinerTreeFeasible i) :
    ∃ S : Finset ℕ, S.card ≤ i.2.2.2 + 1 ∧ (∀ v ∈ S, v < i.1) ∧ (∀ t ∈ i.2.2.1, t ∈ S) ∧
      ∀ P : ℕ → Prop, (∃ a ∈ S, P a) → (∃ b ∈ S, ¬ P b) →
        ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b ∧ Joined i.2.1 a b := by
  classical
  obtain ⟨T, sub, cost, lt, join⟩ := h
  have unitT : ∀ e ∈ T, e.2.2 = 1 := fun e he => unit e (sub.subset he)
  let H := SteinerTree.Graph i T
  let o : Fin i.1 := ⟨0, lt 0 root⟩
  let C : Finset (Fin i.1) := Finset.univ.filter fun v => H.Reachable v o
  have mem {v : Fin i.1} : v ∈ C ↔ H.Reachable v o := by simp [C]
  have closer (v : Fin i.1) (hv : v ∈ C.erase o) :
      ∃ w, H.Adj v w ∧ H.dist w o < H.dist v o := by
    obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨p, hp⟩ := (mem.mp hv).exists_walk_length_eq_dist
    cases p with
    | nil => exact (hne rfl).elim
    | cons ha p => exact ⟨_, ha, hp ▸ Nat.lt_succ_of_le (SimpleGraph.dist_le p)⟩
  choose! next adj less using closer
  have size : C.card ≤ T.length + 1 := by
    let edge (v : Fin i.1) : ℕ × ℕ × ℕ :=
      if (v.val, (next v).val, 1) ∈ T then (v.val, (next v).val, 1) else ((next v).val, v.val, 1)
    have maps : Set.MapsTo edge (C.erase o) T.toFinset := by
      intro v hv
      have := ((graph_adj unitT).mp (adj v hv)).2
      dsimp only [edge]
      split
      · simpa
      · simpa using this.resolve_left ‹_›
    have inj : Set.InjOn edge (C.erase o) := by
      intro v hv w hw he
      by_contra hne
      have hne' : v.val ≠ w.val := fun h => hne (Fin.ext h)
      have swap : next v = w ∧ next w = v := by
        dsimp only [edge] at he
        split at he <;> split at he <;> simp only [Prod.mk.injEq] at he <;>
          first
          | exact absurd he.1 hne'
          | exact absurd he.2.1 hne'
          | exact ⟨Fin.ext he.2.1, Fin.ext he.1.symm⟩
          | exact ⟨Fin.ext he.1, Fin.ext he.2.1.symm⟩
      have h₁ := less v hv
      have h₂ := less w hw
      rw [swap.1] at h₁
      rw [swap.2] at h₂
      omega
    have := (Finset.card_le_card_of_injOn edge maps inj).trans T.toFinset_card_le
    rw [Finset.card_erase_of_mem (mem.mpr (.refl _))] at this
    omega
  rw [sum_unit unitT] at cost
  refine ⟨C.image Fin.val, Finset.card_image_le.trans (by omega), ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact u.isLt
  · intro t ht
    exact Finset.mem_image.mpr ⟨⟨t, lt t ht⟩, mem.mpr (join t ht _ 0 root _), rfl⟩
  · rintro P ⟨a, ha, hPa⟩ ⟨b, hb, hPb⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨p⟩ := (mem.mp hu).trans (mem.mp hv).symm
    obtain ⟨d, -, ⟨hd, hP⟩, hd'⟩ := p.exists_boundary_dart
      {x | H.Reachable x o ∧ P x.val} ⟨mem.mp hu, hPa⟩ (fun h => hPb h.2)
    have hs : H.Reachable d.snd o := d.adj.symm.reachable.trans hd
    exact ⟨_, Finset.mem_image_of_mem _ (mem.mpr hd), _, Finset.mem_image_of_mem _ (mem.mpr hs),
      hP, fun h => hd' ⟨hs, h⟩,
      ((graph_adj unitT).mp d.adj).2.imp (fun h => sub.subset h) (fun h => sub.subset h)⟩

/-- A set of at most `K + 1` vertices that contains `0` and all terminals gives a solution if every
vertex of it but `0` has an edge to a vertex of it of smaller rank `d`. -/
private theorem feasible_of_descent {i : SteinerTreeInstance} (nodup : i.2.1.Nodup)
    (unit : ∀ e ∈ i.2.1, e.2.2 = 1) {S : Finset ℕ} (lt : ∀ v ∈ S, v < i.1) (root : 0 ∈ S)
    (term : ∀ t ∈ i.2.2.1, t ∈ S) (card : S.card ≤ i.2.2.2 + 1) (d : ℕ → ℕ)
    (step : ∀ v ∈ S, v ≠ 0 → ∃ w ∈ S, d w < d v ∧ Joined i.2.1 v w) :
    SteinerTreeFeasible i := by
  classical
  choose! next mem less joined using step
  let edge (v : ℕ) : ℕ × ℕ × ℕ := if (v, next v, 1) ∈ i.2.1 then (v, next v, 1) else (next v, v, 1)
  let T := i.2.1.filter fun e => e ∈ (S.erase 0).image edge
  have sub : T.Sublist i.2.1 := List.filter_sublist
  have unitT : ∀ e ∈ T, e.2.2 = 1 := fun e he => unit e (sub.subset he)
  have short : T.length ≤ i.2.2.2 := by
    rw [← List.toFinset_card_of_nodup (nodup.sublist sub)]
    have h₁ : T.toFinset ⊆ (S.erase 0).image edge := fun e he => by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    have h₂ := (Finset.card_le_card h₁).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem root] at h₂
    omega
  let o : Fin i.1 := ⟨0, lt 0 root⟩
  have reach := reachable_of_descent (H := SteinerTree.Graph i T) (P := fun v => v.val ∈ S)
    (o := o) (fun v => d v.val) fun v hv hne => by
      have h0 : v.val ≠ 0 := fun h => hne (Fin.ext h)
      refine ⟨⟨next v, lt _ (mem v hv h0)⟩, mem v hv h0, (graph_adj unitT).mpr ⟨?_, ?_⟩,
        less v hv h0⟩
      · intro h
        exact (less v hv h0).ne' (congrArg (fun x : Fin i.1 => d x.val) h)
      · have hm : edge v ∈ (S.erase 0).image edge :=
          Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h0, hv⟩)
        by_cases h : (v.val, next v, 1) ∈ i.2.1
        · exact .inl (List.mem_filter.mpr ⟨h, by simpa [edge, h] using hm⟩)
        · exact .inr (List.mem_filter.mpr
            ⟨(joined v hv h0).resolve_left h, by simpa [edge, h] using hm⟩)
  refine ⟨T, sub, by rwa [sum_unit unitT], fun t ht => lt t (term t ht), ?_⟩
  intro a ha ha' b hb hb'
  exact (reach ⟨a, ha'⟩ (term a ha)).trans (reach ⟨b, hb'⟩ (term b hb)).symm

/-! ### The construction -/

/-- The path of vertex `u`, as a list of nodes of a tree with the nodes `0, …, 3 q + 4 m`.

* Node `0` is the centre, and node `x + 1` with `x < 3 q` is the leaf of element `x`.
* The `i`th set has the teeth `3 q + i + 1`, `3 q + m + i + 1`, `3 q + 2 m + i + 1` and the hub
  `3 q + 3 m + i + 1`. The first tooth and the hub hang at the centre, the other teeth at the hub.

The vertices below `3 q + 3 m + 2` are the terminals: `0` is a path at the centre, and `z + 1` is a
path at node `z`. They are followed by the two bars and the three picks of all sets, in five blocks
of `m` vertices. The `i`th set has the members `e i 0`, `e i 1` and `e i 2`. -/
private def route (q m : ℕ) (e : ℕ → ℕ → ℕ) (u : ℕ) : List ℕ :=
  if u < 3 * q + 3 * m + 2 then [u - 1]
  else if u < 3 * q + 4 * m + 2 then
    let i := u - (3 * q + 3 * m + 2)
    [3 * q + i + 1, 0, 3 * q + 3 * m + i + 1]
  else if u < 3 * q + 5 * m + 2 then
    let i := u - (3 * q + 4 * m + 2)
    [3 * q + m + i + 1, 3 * q + 3 * m + i + 1, 3 * q + 2 * m + i + 1]
  else if u < 3 * q + 6 * m + 2 then
    let i := u - (3 * q + 5 * m + 2)
    [e i 0 + 1, 0, 3 * q + i + 1]
  else if u < 3 * q + 7 * m + 2 then
    let i := u - (3 * q + 6 * m + 2)
    [e i 1 + 1, 0, 3 * q + 3 * m + i + 1, 3 * q + m + i + 1]
  else
    let i := u - (3 * q + 7 * m + 2)
    [e i 2 + 1, 0, 3 * q + 3 * m + i + 1, 3 * q + 2 * m + i + 1]

/-- The nodes that the paths of `u` and `v` share. -/
private def meet (q m : ℕ) (e : ℕ → ℕ → ℕ) (u v : ℕ) : List ℕ :=
  (route q m e u).flatMap fun z => (route q m e v).flatMap fun w => if z = w then [z] else []

/-- The edges among the vertices `vs`: two vertices are adjacent when their paths share a node. -/
private def edgeList (q m : ℕ) (e : ℕ → ℕ → ℕ) (vs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (vs.product vs).filterMap fun p =>
    if p.1 < p.2 ∧ 0 < (meet q m e p.1 p.2).length then some (p.1, p.2, 1) else none

/-- The Steiner tree instance of the `m` sets `{e i 0, e i 1, e i 2}` in a universe of `3 q`
elements. -/
private def gadget (q m : ℕ) (e : ℕ → ℕ → ℕ) : SteinerTreeInstance :=
  (3 * q + 8 * m + 2, edgeList q m e (List.range (3 * q + 8 * m + 2)),
    List.range (3 * q + 3 * m + 2), 4 * q + 5 * m + 1)

section

variable {q m : ℕ} {e : ℕ → ℕ → ℕ}

private theorem route_terminal {u : ℕ} (h : u < 3 * q + 3 * m + 2) : route q m e u = [u - 1] :=
  ite_eq_left h

private theorem route_bar₁ {i : ℕ} (h : i < m) :
    route q m e (3 * q + 3 * m + 2 + i) = [3 * q + i + 1, 0, 3 * q + 3 * m + i + 1] := by
  unfold route
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

private theorem route_bar₂ {i : ℕ} (h : i < m) :
    route q m e (3 * q + 4 * m + 2 + i) =
      [3 * q + m + i + 1, 3 * q + 3 * m + i + 1, 3 * q + 2 * m + i + 1] := by
  unfold route
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

private theorem route_pick₀ {i : ℕ} (h : i < m) :
    route q m e (3 * q + 5 * m + 2 + i) = [e i 0 + 1, 0, 3 * q + i + 1] := by
  unfold route
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  simp

private theorem route_pick₁ {i : ℕ} (h : i < m) :
    route q m e (3 * q + 6 * m + 2 + i) =
      [e i 1 + 1, 0, 3 * q + 3 * m + i + 1, 3 * q + m + i + 1] := by
  unfold route
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

private theorem route_pick₂ {i : ℕ} :
    route q m e (3 * q + 7 * m + 2 + i) =
      [e i 2 + 1, 0, 3 * q + 3 * m + i + 1, 3 * q + 2 * m + i + 1] := by
  unfold route
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

private theorem route_cases {u : ℕ} (hu : u < 3 * q + 8 * m + 2) :
    u < 3 * q + 3 * m + 2 ∨ ∃ i < m, u = 3 * q + 3 * m + 2 + i ∨ u = 3 * q + 4 * m + 2 + i ∨
      u = 3 * q + 5 * m + 2 + i ∨ u = 3 * q + 6 * m + 2 + i ∨ u = 3 * q + 7 * m + 2 + i := by
  by_cases h₀ : u < 3 * q + 3 * m + 2
  · exact .inl h₀
  by_cases h₁ : u < 3 * q + 4 * m + 2
  · exact .inr ⟨u - (3 * q + 3 * m + 2), by omega, by omega⟩
  by_cases h₂ : u < 3 * q + 5 * m + 2
  · exact .inr ⟨u - (3 * q + 4 * m + 2), by omega, by omega⟩
  by_cases h₃ : u < 3 * q + 6 * m + 2
  · exact .inr ⟨u - (3 * q + 5 * m + 2), by omega, by omega⟩
  by_cases h₄ : u < 3 * q + 7 * m + 2
  · exact .inr ⟨u - (3 * q + 6 * m + 2), by omega, by omega⟩
  · exact .inr ⟨u - (3 * q + 7 * m + 2), by omega, by omega⟩

private theorem mem_route {u z : ℕ} (hu : u < 3 * q + 8 * m + 2) (hz : z ∈ route q m e u) :
    (u < 3 * q + 3 * m + 2 ∧ z = u - 1) ∨ ∃ i < m,
      (u = 3 * q + 3 * m + 2 + i ∧ (z = 3 * q + i + 1 ∨ z = 0 ∨ z = 3 * q + 3 * m + i + 1)) ∨
      (u = 3 * q + 4 * m + 2 + i ∧
        (z = 3 * q + m + i + 1 ∨ z = 3 * q + 3 * m + i + 1 ∨ z = 3 * q + 2 * m + i + 1)) ∨
      (u = 3 * q + 5 * m + 2 + i ∧ (z = e i 0 + 1 ∨ z = 0 ∨ z = 3 * q + i + 1)) ∨
      (u = 3 * q + 6 * m + 2 + i ∧
        (z = e i 1 + 1 ∨ z = 0 ∨ z = 3 * q + 3 * m + i + 1 ∨ z = 3 * q + m + i + 1)) ∨
      (u = 3 * q + 7 * m + 2 + i ∧
        (z = e i 2 + 1 ∨ z = 0 ∨ z = 3 * q + 3 * m + i + 1 ∨ z = 3 * q + 2 * m + i + 1)) := by
  rcases route_cases hu with h | ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · rw [route_terminal h] at hz
    exact .inl ⟨h, by simpa using hz⟩
  all_goals refine .inr ⟨i, hi, ?_⟩
  · rw [route_bar₁ hi] at hz
    exact .inl ⟨rfl, by simpa using hz⟩
  · rw [route_bar₂ hi] at hz
    exact .inr (.inl ⟨rfl, by simpa using hz⟩)
  · rw [route_pick₀ hi] at hz
    exact .inr (.inr (.inl ⟨rfl, by simpa using hz⟩))
  · rw [route_pick₁ hi] at hz
    exact .inr (.inr (.inr (.inl ⟨rfl, by simpa using hz⟩)))
  · rw [route_pick₂] at hz
    exact .inr (.inr (.inr (.inr ⟨rfl, by simpa using hz⟩)))

private theorem mem_edgeList {vs : List ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ edgeList q m e vs ↔ x.1 ∈ vs ∧ x.2.1 ∈ vs ∧ x.1 < x.2.1 ∧ x.2.2 = 1 ∧
      ∃ z ∈ route q m e x.1, z ∈ route q m e x.2.1 := by
  obtain ⟨u, v, w⟩ := x
  have shared : 0 < (meet q m e u v).length ↔ ∃ z ∈ route q m e u, z ∈ route q m e v := by
    simp only [meet, List.length_pos_iff_exists_mem, List.mem_flatMap]
    constructor
    · rintro ⟨y, z, hz, w, hw, hy⟩
      by_cases h : z = w
      · exact ⟨z, hz, h ▸ hw⟩
      · simp [h] at hy
    · rintro ⟨z, hz, hz'⟩
      exact ⟨z, z, hz, z, hz', by simp⟩
  simp only [edgeList, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, h⟩
    split at h
    · rename_i hlt
      obtain ⟨rfl, rfl, rfl⟩ : a = u ∧ b = v ∧ 1 = w := by simpa using h
      obtain ⟨ha, hb⟩ := List.mem_product.mp hab
      exact ⟨ha, hb, hlt.1, rfl, shared.mp hlt.2⟩
    · simp at h
  · rintro ⟨ha, hb, hlt, rfl, h⟩
    exact ⟨u, v, List.mem_product.mpr ⟨ha, hb⟩, ite_eq_left ⟨hlt, shared.mpr h⟩⟩

private theorem joined_iff {u v : ℕ} : Joined (gadget q m e).2.1 u v ↔
    u ≠ v ∧ u < 3 * q + 8 * m + 2 ∧ v < 3 * q + 8 * m + 2 ∧
      ∃ z ∈ route q m e u, z ∈ route q m e v := by
  rw [Joined, gadget, mem_edgeList, mem_edgeList]
  simp only [List.mem_range, true_and]
  constructor
  · rintro (⟨hu, hv, h, z, hz, hz'⟩ | ⟨hv, hu, h, z, hz, hz'⟩)
    · exact ⟨h.ne, hu, hv, z, hz, hz'⟩
    · exact ⟨h.ne', hu, hv, z, hz', hz⟩
  · rintro ⟨hne, hu, hv, z, hz, hz'⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact .inl ⟨hu, hv, h, z, hz, hz'⟩
    · exact .inr ⟨hv, hu, h, z, hz', hz⟩

private theorem unit_edgeList : ∀ x ∈ (gadget q m e).2.1, x.2.2 = 1 :=
  fun _ h => (mem_edgeList.mp h).2.2.2.1

private theorem nodup_edgeList : (gadget q m e).2.1.Nodup := by
  refine (List.nodup_range.product List.nodup_range).filterMap ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ x hx hx'
  split at hx <;> split at hx' <;> simp only [Option.mem_def, Option.some.injEq,
    reduceCtorEq] at hx hx'
  simpa using hx.trans hx'.symm

/-- The vertices whose paths contain a given tooth of the `i`th set, or its hub. -/
private theorem owner (he : ∀ i < m, ∀ j < 3, e i j < 3 * q) {b z i : ℕ}
    (hb : b < 3 * q + 8 * m + 2) (hz : z ∈ route q m e b) (hi : i < m) :
    (z = 3 * q + i + 1 → b = z + 1 ∨ b = 3 * q + 3 * m + 2 + i ∨ b = 3 * q + 5 * m + 2 + i) ∧
    (z = 3 * q + m + i + 1 →
      b = z + 1 ∨ b = 3 * q + 4 * m + 2 + i ∨ b = 3 * q + 6 * m + 2 + i) ∧
    (z = 3 * q + 2 * m + i + 1 →
      b = z + 1 ∨ b = 3 * q + 4 * m + 2 + i ∨ b = 3 * q + 7 * m + 2 + i) ∧
    (z = 3 * q + 3 * m + i + 1 → b = 3 * q + 3 * m + 2 + i ∨ b = 3 * q + 4 * m + 2 + i ∨
      b = 3 * q + 6 * m + 2 + i ∨ b = 3 * q + 7 * m + 2 + i) := by
  rcases mem_route hb hz with h | ⟨k, hk, h⟩
  · omega
  · have h₀ := he k hk 0 (by decide)
    have h₁ := he k hk 1 (by decide)
    have h₂ := he k hk 2 (by decide)
    omega

/-- For the bars `a`, `b` and the picks `c`, `d`, `f` of a set, the first tooth needs `a` or `c`,
the second needs `b` or `d`, and the third needs `b` or `f`. The bar `b` and its two teeth are
connected to the rest by `a`, `d` or `f`. All this takes two of the five paths, and three if a pick
is among them. -/
private theorem three_of_pick {a b c d f : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable f] (h₁ : a ∨ c) (h₂ : b ∨ d) (h₃ : b ∨ f) (h₄ : a ∨ d ∨ f) :
    2 + (if c ∨ d ∨ f then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) +
      (if c then 1 else 0) + (if d then 1 else 0) + (if f then 1 else 0) := by
  grind

/-- The sets with a pick in a solution are at most `q` in number and cover all elements. -/
private theorem cover_of_feasible (he : ∀ i < m, ∀ j < 3, e i j < 3 * q)
    (h : SteinerTreeFeasible (gadget q m e)) :
    ∃ I ⊆ Finset.range m, I.card ≤ q ∧ ∀ x < 3 * q, ∃ i ∈ I, ∃ j < 3, e i j = x := by
  classical
  obtain ⟨S, card, lt, term, cut⟩ := exists_connected unit_edgeList (by simp [gadget]) h
  replace term {t : ℕ} (ht : t < 3 * q + 3 * m + 2) : t ∈ S := term t (List.mem_range.mpr ht)
  have leave (P : ℕ → Prop) {t : ℕ} (ht : t < 3 * q + 3 * m + 2) (hP : P t) (h0 : ¬ P 0) :
      ∃ a < 3 * q + 8 * m + 2, ∃ b ∈ S, P a ∧ ¬ P b ∧ b < 3 * q + 8 * m + 2 ∧
        ∃ z ∈ route q m e a, z ∈ route q m e b := by
    obtain ⟨a, _, b, hb, hPa, hPb, hj⟩ := cut P ⟨t, term ht, hP⟩ ⟨0, term (by omega), h0⟩
    obtain ⟨-, ha, hb', hz⟩ := joined_iff.mp hj
    exact ⟨a, ha, b, hb, hPa, hPb, hb', hz⟩
  have alone {t : ℕ} (ht : t < 3 * q + 3 * m + 2) (h0 : t ≠ 0) :
      ∃ b ∈ S, b ≠ t ∧ b < 3 * q + 8 * m + 2 ∧ t - 1 ∈ route q m e b := by
    obtain ⟨_, -, b, hb, rfl, hne, hb', z, hz, hz'⟩ := leave (· = t) ht rfl h0.symm
    rw [route_terminal ht, List.mem_singleton] at hz
    exact ⟨b, hb, hne, hb', hz ▸ hz'⟩
  let χ (v : ℕ) : ℕ := if v ∈ S then 1 else 0
  let I := (Finset.range m).filter fun i => 3 * q + 5 * m + 2 + i ∈ S ∨
    3 * q + 6 * m + 2 + i ∈ S ∨ 3 * q + 7 * m + 2 + i ∈ S
  have local_count (i : ℕ) (hi : i ∈ Finset.range m) :
      2 + (if 3 * q + 5 * m + 2 + i ∈ S ∨ 3 * q + 6 * m + 2 + i ∈ S ∨
        3 * q + 7 * m + 2 + i ∈ S then 1 else 0) ≤
      χ (3 * q + 3 * m + 2 + i) + χ (3 * q + 4 * m + 2 + i) + χ (3 * q + 5 * m + 2 + i) +
        χ (3 * q + 6 * m + 2 + i) + χ (3 * q + 7 * m + 2 + i) := by
    replace hi := Finset.mem_range.mp hi
    have g₁ : 3 * q + 3 * m + 2 + i ∈ S ∨ 3 * q + 5 * m + 2 + i ∈ S := by
      obtain ⟨b, hb, hne, hb', hz⟩ := alone (t := 3 * q + i + 2) (by omega) (by omega)
      rcases (owner he hb' hz hi).1 (by omega) with h | rfl | rfl
      · omega
      · exact .inl hb
      · exact .inr hb
    have g₂ : 3 * q + 4 * m + 2 + i ∈ S ∨ 3 * q + 6 * m + 2 + i ∈ S := by
      obtain ⟨b, hb, hne, hb', hz⟩ := alone (t := 3 * q + m + i + 2) (by omega) (by omega)
      rcases (owner he hb' hz hi).2.1 (by omega) with h | rfl | rfl
      · omega
      · exact .inl hb
      · exact .inr hb
    have g₃ : 3 * q + 4 * m + 2 + i ∈ S ∨ 3 * q + 7 * m + 2 + i ∈ S := by
      obtain ⟨b, hb, hne, hb', hz⟩ := alone (t := 3 * q + 2 * m + i + 2) (by omega) (by omega)
      rcases (owner he hb' hz hi).2.2.1 (by omega) with h | rfl | rfl
      · omega
      · exact .inl hb
      · exact .inr hb
    have g₄ : 3 * q + 3 * m + 2 + i ∈ S ∨ 3 * q + 6 * m + 2 + i ∈ S ∨
        3 * q + 7 * m + 2 + i ∈ S := by
      obtain ⟨a, ha, b, hb, hPa, hPb, hb', z, hz, hz'⟩ := leave
        (fun v => v = 3 * q + 4 * m + 2 + i ∨ v = 3 * q + m + i + 2 ∨ v = 3 * q + 2 * m + i + 2)
        (t := 3 * q + m + i + 2) (by omega) (by omega) (by omega)
      have hz : z = 3 * q + m + i + 1 ∨ z = 3 * q + 2 * m + i + 1 ∨ z = 3 * q + 3 * m + i + 1 := by
        rcases hPa with rfl | rfl | rfl
        · rw [route_bar₂ hi] at hz
          simp at hz
          omega
        · rw [route_terminal (by omega), List.mem_singleton] at hz
          omega
        · rw [route_terminal (by omega), List.mem_singleton] at hz
          omega
      have own := owner he hb' hz' hi
      have : b = 3 * q + 3 * m + 2 + i ∨ b = 3 * q + 6 * m + 2 + i ∨
        b = 3 * q + 7 * m + 2 + i := by omega
      rcases this with rfl | rfl | rfl
      · exact .inl hb
      · exact .inr (.inl hb)
      · exact .inr (.inr hb)
    exact three_of_pick g₁ g₂ g₃ g₄
  have total : 3 * q + 3 * m + 2 + ∑ i ∈ Finset.range m, (χ (3 * q + 3 * m + 2 + i) +
      χ (3 * q + 4 * m + 2 + i) + χ (3 * q + 5 * m + 2 + i) + χ (3 * q + 6 * m + 2 + i) +
        χ (3 * q + 7 * m + 2 + i)) ≤ S.card := by
    have h₁ : S.card = ∑ v ∈ Finset.range (3 * q + 3 * m + 2 + m + m + m + m + m), χ v := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨fun hv => ⟨?_, hv⟩, fun hv => hv.2⟩
      have : v < 3 * q + 8 * m + 2 := lt v hv
      omega
    have h₂ : ∑ v ∈ Finset.range (3 * q + 3 * m + 2), χ v = 3 * q + 3 * m + 2 := by
      rw [Finset.sum_congr rfl fun v hv => ite_eq_left (term (Finset.mem_range.mp hv))]
      simp
    simp only [Finset.sum_range_add, h₂] at h₁
    rw [show 3 * q + 4 * m + 2 = 3 * q + 3 * m + 2 + m by omega,
      show 3 * q + 5 * m + 2 = 3 * q + 3 * m + 2 + m + m by omega,
      show 3 * q + 6 * m + 2 = 3 * q + 3 * m + 2 + m + m + m by omega,
      show 3 * q + 7 * m + 2 = 3 * q + 3 * m + 2 + m + m + m + m by omega]
    simp only [Finset.sum_add_distrib]
    omega
  refine ⟨I, Finset.filter_subset _ _, ?_, fun x hx => ?_⟩
  · have := Finset.sum_le_sum local_count
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_boole,
      Nat.cast_id] at this
    change S.card ≤ 4 * q + 5 * m + 1 + 1 at card
    change _ + I.card ≤ _ at this
    simp only [smul_eq_mul] at this
    omega
  · obtain ⟨b, hb, hne, hb', hz⟩ := alone (t := x + 2) (by omega) (by omega)
    rcases mem_route hb' hz with h | ⟨i, hi, h⟩
    · omega
    · have h₀ := he i hi 0 (by decide)
      have h₁ := he i hi 1 (by decide)
      have h₂ := he i hi 2 (by decide)
      have : (b = 3 * q + 5 * m + 2 + i ∧ e i 0 = x) ∨ (b = 3 * q + 6 * m + 2 + i ∧ e i 1 = x) ∨
        (b = 3 * q + 7 * m + 2 + i ∧ e i 2 = x) := by omega
      have mem := Finset.mem_range.mpr hi
      rcases this with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨mem, .inl hb⟩, 0, by decide, hj⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨mem, .inr (.inl hb)⟩, 1, by decide, hj⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨mem, .inr (.inr hb)⟩, 2, by decide, hj⟩

/-- A cover by at most `q` sets gives a solution: the picks of the sets in the cover and the bars of
the other sets connect all terminals. -/
private theorem feasible_of_cover {I : Finset ℕ} (hI : I ⊆ Finset.range m) (hc : I.card ≤ q)
    (cover : ∀ x < 3 * q, ∃ i ∈ I, ∃ j < 3, e i j = x) :
    SteinerTreeFeasible (gadget q m e) := by
  classical
  let used (i : ℕ) : Finset ℕ := if i ∈ I then
      {3 * q + 5 * m + 2 + i, 3 * q + 6 * m + 2 + i, 3 * q + 7 * m + 2 + i}
    else {3 * q + 3 * m + 2 + i, 3 * q + 4 * m + 2 + i}
  let S := Finset.range (3 * q + 3 * m + 2) ∪ (Finset.range m).biUnion used
  have card : S.card ≤ 4 * q + 5 * m + 1 + 1 := by
    have h₁ : ∀ i ∈ Finset.range m, (used i).card ≤ 2 + if i ∈ I then 1 else 0 := fun i _ => by
      dsimp only [used]
      split
      · exact Finset.card_le_three
      · exact Finset.card_le_two
    have h₂ := (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum h₁)) (Finset.range (3 * q + 3 * m + 2)).card)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hI, Finset.card_range, Finset.card_range, smul_eq_mul,
      Nat.cast_id] at h₂
    change S.card ≤ _ at h₂
    omega
  have term {v : ℕ} (hv : v < 3 * q + 3 * m + 2) : v ∈ S :=
    Finset.mem_union_left _ (Finset.mem_range.mpr hv)
  have on {i v : ℕ} (hi : i < m) (hv : v ∈ used i) : v ∈ S :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hv⟩)
  have lt : ∀ v ∈ S, v < 3 * q + 8 * m + 2 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · have := Finset.mem_range.mp h
      omega
    · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
      have := Finset.mem_range.mp hi
      dsimp only [used] at h
      split at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;> omega
  -- The distance to vertex `0`.
  let d (v : ℕ) : ℕ := if v < 2 then v else if v < 3 * q + 3 * m + 2 then 3 else
    if 3 * q + 4 * m + 2 ≤ v ∧ v < 3 * q + 5 * m + 2 then 2 else 1
  have d_term {v : ℕ} (h : 2 ≤ v) (h' : v < 3 * q + 3 * m + 2) : d v = 3 := by
    dsimp only [d]
    rw [ite_eq_right (by omega), ite_eq_left h']
  have d_bar₁ {i : ℕ} (hi : i < m) : d (3 * q + 3 * m + 2 + i) = 1 := by
    dsimp only [d]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have d_bar₂ {i : ℕ} (hi : i < m) : d (3 * q + 4 * m + 2 + i) = 2 := by
    dsimp only [d]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have d_pick {v : ℕ} (h : 3 * q + 5 * m + 2 ≤ v) : d v = 1 := by
    dsimp only [d]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine feasible_of_descent nodup_edgeList unit_edgeList lt (term (by omega))
    (fun t ht => term (List.mem_range.mp ht)) card d fun v hv hv0 => ?_
  have go {w z : ℕ} (hw : w ∈ S) (hz : z ∈ route q m e v) (hz' : z ∈ route q m e w)
      (hd : d w < d v) : ∃ w ∈ S, d w < d v ∧ Joined (gadget q m e).2.1 v w :=
    ⟨w, hw, hd, joined_iff.mpr ⟨fun h => hd.ne' (congrArg d h), lt v hv, lt w hw, z, hz, hz'⟩⟩
  have d_zero : d 0 = 0 := rfl
  have zero : 0 ∈ route q m e 0 := by rw [route_terminal (by omega)]; exact .head _
  rcases Finset.mem_union.mp hv with h | h
  · have hvr := Finset.mem_range.mp h
    have self : v - 1 ∈ route q m e v := by rw [route_terminal hvr]; exact .head _
    by_cases h₁ : v = 1
    · subst h₁
      exact go (term (by omega)) self zero (by simp [d])
    have dv := d_term (by omega) hvr
    by_cases h₂ : v < 3 * q + 2
    · obtain ⟨i, hi, j, hj, hx⟩ := cover (v - 2) (by omega)
      have him := Finset.mem_range.mp (hI hi)
      have hv' : v - 1 = e i j + 1 := by omega
      rw [hv'] at self
      interval_cases j
      · exact go (w := 3 * q + 5 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₀ him]) (by rw [d_pick (by omega), dv]; decide)
      · exact go (w := 3 * q + 6 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₁ him]) (by rw [d_pick (by omega), dv]; decide)
      · exact go (w := 3 * q + 7 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₂]) (by rw [d_pick (by omega), dv]; decide)
    by_cases h₃ : v < 3 * q + m + 2
    · obtain ⟨i, rfl⟩ : ∃ i, v = 3 * q + i + 2 := ⟨v - (3 * q + 2), by omega⟩
      have him : i < m := by omega
      by_cases hi : i ∈ I
      · exact go (w := 3 * q + 5 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₀ him]) (by rw [d_pick (by omega), dv]; decide)
      · exact go (w := 3 * q + 3 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_bar₁ him]) (by rw [d_bar₁ him, dv]; decide)
    by_cases h₄ : v < 3 * q + 2 * m + 2
    · obtain ⟨i, rfl⟩ : ∃ i, v = 3 * q + m + i + 2 := ⟨v - (3 * q + m + 2), by omega⟩
      have him : i < m := by omega
      by_cases hi : i ∈ I
      · exact go (w := 3 * q + 6 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₁ him]) (by rw [d_pick (by omega), dv]; decide)
      · exact go (w := 3 * q + 4 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_bar₂ him]) (by rw [d_bar₂ him, dv]; decide)
    · obtain ⟨i, rfl⟩ : ∃ i, v = 3 * q + 2 * m + i + 2 := ⟨v - (3 * q + 2 * m + 2), by omega⟩
      have him : i < m := by omega
      by_cases hi : i ∈ I
      · exact go (w := 3 * q + 7 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_pick₂]) (by rw [d_pick (by omega), dv]; decide)
      · exact go (w := 3 * q + 4 * m + 2 + i) (on him (by simp [used, hi])) self
          (by simp [route_bar₂ him]) (by rw [d_bar₂ him, dv]; decide)
  · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
    have him := Finset.mem_range.mp hi
    by_cases hi : i ∈ I
    · simp only [used, hi, ite_true, Finset.mem_insert, Finset.mem_singleton] at h
      refine go (term (by omega : 0 < _)) ?_ zero
        (by rw [d_pick (v := v) (by omega), d_zero]; decide)
      rcases h with rfl | rfl | rfl
      · simp [route_pick₀ him]
      · simp [route_pick₁ him]
      · simp [route_pick₂]
    · simp only [used, hi, ite_false, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact go (term (by omega : 0 < _)) (by simp [route_bar₁ him]) zero
          (by rw [d_bar₁ him, d_zero]; decide)
      · exact go (w := 3 * q + 3 * m + 2 + i) (z := 3 * q + 3 * m + i + 1)
          (on him (by simp [used, hi])) (by simp [route_bar₂ him]) (by simp [route_bar₁ him])
          (by rw [d_bar₁ him, d_bar₂ him]; decide)

/-- The parent of a node other than the centre: the hub for the last two teeth of a set, and the
centre `0` for all other nodes. -/
private def up (q m v : ℕ) : ℕ :=
  if 3 * q + m + 1 ≤ v ∧ v < 3 * q + 2 * m + 1 then v + 2 * m
  else if 3 * q + 2 * m + 1 ≤ v ∧ v < 3 * q + 3 * m + 1 then v + m else 0

/-- Adjacency in the tree. -/
private abbrev Near (q m v w : ℕ) : Prop :=
  v ≠ w ∧ ((v ≠ 0 ∧ w = up q m v) ∨ (w ≠ 0 ∧ v = up q m w))

/-- `route` lists the nodes of a path in the tree. -/
private theorem route_path (he : ∀ i < m, ∀ j < 3, e i j < 3 * q) {u : ℕ}
    (hu : u < 3 * q + 8 * m + 2) :
    (∀ z ∈ route q m e u, z < 3 * q + 4 * m + 1) ∧ (route q m e u).Nodup ∧
      route q m e u ≠ [] ∧ (route q m e u).IsChain (Near q m) := by
  have low {v : ℕ} (h : v < 3 * q + m + 1) : up q m v = 0 := by
    unfold up
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hub {v : ℕ} (h : 3 * q + 3 * m + 1 ≤ v) : up q m v = 0 := by
    unfold up
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have left {i : ℕ} (h : i < m) : up q m (3 * q + m + i + 1) = 3 * q + 3 * m + i + 1 := by
    unfold up
    rw [ite_eq_left (by omega)]
    omega
  have right {i : ℕ} (h : i < m) : up q m (3 * q + 2 * m + i + 1) = 3 * q + 3 * m + i + 1 := by
    unfold up
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  rcases route_cases hu with h | ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · rw [route_terminal h]
    simp
    omega
  · have h₁ := low (v := 3 * q + i + 1) (by omega)
    have h₂ := hub (v := 3 * q + 3 * m + i + 1) (by omega)
    rw [route_bar₁ hi]
    simp
    omega
  · have h₁ := left hi
    have h₂ := right hi
    rw [route_bar₂ hi]
    simp
    omega
  · have h₀ := he i hi 0 (by decide)
    have h₁ := low (v := e i 0 + 1) (by omega)
    have h₂ := low (v := 3 * q + i + 1) (by omega)
    rw [route_pick₀ hi]
    simp
    omega
  · have h₀ := he i hi 1 (by decide)
    have h₁ := low (v := e i 1 + 1) (by omega)
    have h₂ := hub (v := 3 * q + 3 * m + i + 1) (by omega)
    have h₃ := left hi
    rw [route_pick₁ hi]
    simp
    omega
  · have h₀ := he i hi 2 (by decide)
    have h₁ := low (v := e i 2 + 1) (by omega)
    have h₂ := hub (v := 3 * q + 3 * m + i + 1) (by omega)
    have h₃ := right hi
    rw [route_pick₂]
    simp
    omega

private theorem isUndirectedPathGraph_gadget (he : ∀ i < m, ∀ j < 3, e i j < 3 * q) :
    IsUndirectedPathGraph (SteinerTree.Graph (gadget q m e) (gadget q m e).2.1) := by
  classical
  have up_lt (v : Fin (3 * q + 4 * m + 1)) : up q m v < 3 * q + 4 * m + 1 := by
    unfold up
    split_ifs <;> omega
  let o : Fin (3 * q + 4 * m + 1) := ⟨0, by omega⟩
  have ne_o {v : Fin (3 * q + 4 * m + 1)} : v ≠ o ↔ v.val ≠ 0 := not_congr Fin.ext_iff
  let depth (v : ℕ) := if v = 0 then 0 else if up q m v = 0 then 1 else 2
  let T := SimpleGraph.fromRel fun v w : Fin (3 * q + 4 * m + 1) => v ≠ o ∧ w = ⟨up q m v, up_lt v⟩
  have tree : T.IsTree := by
    refine isTree_of_parent _ o (fun v => depth v) fun v hv => ?_
    replace hv := ne_o.mp hv
    have : up q m (up q m v) = 0 := by
      unfold up
      split_ifs <;> omega
    change depth (up q m v) < depth v
    simp only [depth, hv, this, ite_true, ite_false]
    split_ifs <;> omega
  have walk (u : Fin (3 * q + 8 * m + 2)) : ∃ (a b : Fin (3 * q + 4 * m + 1)) (p : T.Walk a b),
      p.IsPath ∧ ∀ z, z ∈ p.support ↔ z.val ∈ route q m e u := by
    obtain ⟨lt, nodup, ne, chain⟩ := route_path he u.isLt
    obtain ⟨l, hl⟩ : ∃ l : List (Fin (3 * q + 4 * m + 1)), l.map Fin.val = route q m e u :=
      ⟨(route q m e u).pmap Fin.mk lt, by simp [List.map_pmap]⟩
    rw [← hl] at nodup ne chain
    have adj : l.IsChain T.Adj := ((List.isChain_map _).mp chain).imp fun v w h =>
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun hvw => h.1 (congrArg Fin.val hvw),
        h.2.imp (fun h => ⟨ne_o.mpr h.1, Fin.ext h.2⟩) (fun h => ⟨ne_o.mpr h.1, Fin.ext h.2⟩)⟩
    refine ⟨_, _, .ofSupport l (by simpa using ne) adj, ?_, fun z => ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
      exact nodup.of_map _
    · rw [SimpleGraph.Walk.support_ofSupport, ← hl, List.mem_map_of_injective Fin.val_injective]
  choose a b p path mem using walk
  refine ⟨_, T, tree, fun u => (p u).support.toFinset, fun u => ⟨_, _, p u, path u, rfl⟩,
    fun u v huv => ?_⟩
  rw [graph_adj unit_edgeList, and_iff_right huv]
  refine joined_iff.trans ⟨?_, ?_⟩
  · rintro ⟨-, hu, -, z, hz, hz'⟩
    refine ⟨⟨z, (route_path he hu).1 z hz⟩, ?_⟩
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((mem u _).mpr hz),
      List.mem_toFinset.mpr ((mem v _).mpr hz')⟩
  · rintro ⟨z, hz⟩
    obtain ⟨hz, hz'⟩ := Finset.mem_inter.mp hz
    exact ⟨fun h => huv (Fin.ext h), u.isLt, v.isLt, z, (mem u z).mp (List.mem_toFinset.mp hz),
      (mem v z).mp (List.mem_toFinset.mp hz')⟩

end

/-! ### Exact covers -/

/-- The `j`th member of the `i`th set. -/
private def entry (C : List (List ℕ)) (i j : ℕ) : ℕ :=
  (((((C.drop i).take 1).headD []).drop j).take 1).headD 0

private theorem entry_eq (C : List (List ℕ)) (i j : ℕ) : entry C i j = (C.getD i []).getD j 0 := by
  have h {α : Type} (l : List α) (d : α) (k : ℕ) : ((l.drop k).take 1).headD d = l.getD k d := by
    rcases h : l.drop k with _ | ⟨a, t⟩
    · have := List.drop_eq_nil_iff.mp h
      simp [this]
    · have := congrArg List.head? h
      simp only [List.head?_drop, List.head?_cons] at this
      simp [List.getD_eq_getElem?_getD, this]
  rw [entry, h, h]

private theorem mem_set_iff {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) {i x : ℕ} (hi : i < C.length) :
    x ∈ C.getD i [] ↔ ∃ j < 3, entry C i j = x := by
  have hl : (C.getD i []).length = 3 := by
    rw [List.getD_eq_getElem _ _ hi]
    exact (hw _ (List.getElem_mem hi)).1
  simp only [entry_eq]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hl ▸ hj, (List.getD_eq_getElem _ _ hj).trans h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hl.symm ▸ hj, (List.getD_eq_getElem _ _ _).symm.trans h⟩

private theorem entry_lt {q : ℕ} {C : List (List ℕ)} (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    ∀ i < C.length, ∀ j < 3, entry C i j < 3 * q := by
  intro i hi j hj
  have h := (mem_set_iff hw hi).mpr ⟨j, hj, rfl⟩
  rw [List.getD_eq_getElem _ _ hi] at h
  exact (hw _ (List.getElem_mem hi)).2.2 _ h

/-- An exact cover by 3-sets is a cover of the `3q` elements by at most `q` of the sets. -/
private theorem exactCover_iff {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) : ExactCoverBy3SetsFeasible (q, C) ↔
      ∃ I ⊆ Finset.range C.length, I.card ≤ q ∧
        ∀ x < 3 * q, ∃ i ∈ I, ∃ j < 3, entry C i j = x := by
  classical
  constructor
  · rintro ⟨sub, hsub, once⟩
    refine ⟨sub.toFinset.image C.idxOf, ?_, Finset.card_image_le.trans ?_, fun x hx => ?_⟩
    · intro i hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr
        (List.idxOf_lt_length_iff.mpr (hsub.subset (List.mem_toFinset.mp hs)))
    · have disj : ∀ s ∈ sub.toFinset, ∀ t ∈ sub.toFinset, s ≠ t →
          Disjoint s.toFinset t.toFinset := by
        intro s hs t ht hne
        refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
        rw [List.mem_toFinset] at hs ht hx hx'
        exact (once x ((hw s (hsub.subset hs)).2.2 x hx)).unique ⟨hs, hx⟩ ⟨ht, hx'⟩
      have three : ∀ s ∈ sub.toFinset, s.toFinset.card = 3 := fun s hs => by
        obtain ⟨h₁, h₂, -⟩ := hw s (hsub.subset (List.mem_toFinset.mp hs))
        rw [List.toFinset_card_of_nodup h₂, h₁]
      have le : sub.toFinset.biUnion List.toFinset ⊆ Finset.range (3 * q) := by
        intro x hx
        obtain ⟨s, hs, hx⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_range.mpr
          ((hw s (hsub.subset (List.mem_toFinset.mp hs))).2.2 x (List.mem_toFinset.mp hx))
      have := Finset.card_le_card le
      rw [Finset.card_biUnion disj, Finset.sum_congr rfl three, Finset.sum_const, smul_eq_mul,
        Finset.card_range] at this
      omega
    · obtain ⟨s, ⟨hs, hxs⟩, -⟩ := once x hx
      have hi := List.idxOf_lt_length_iff.mpr (hsub.subset hs)
      refine ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hs), (mem_set_iff hw hi).mp ?_⟩
      rwa [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
  · rintro ⟨I, hI, hc, cover⟩
    have all : (List.range C.length).map (fun i => C.getD i []) = C :=
      List.ext_getElem (by simp) (fun i h₁ h₂ => by simp [List.getElem?_eq_getElem h₂])
    have inj : Set.InjOn (fun p : ℕ × ℕ => entry C p.1 p.2) (I ×ˢ Finset.range 3 : Finset _) := by
      refine Finset.injOn_of_surjOn_of_card_le (t := Finset.range (3 * q)) _ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp, hp'⟩ := Finset.mem_product.mp hp
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (entry_lt hw _ (Finset.mem_range.mp (hI hp)) _ (Finset.mem_range.mp hp')))
      · intro x hx
        obtain ⟨i, hi, j, hj, rfl⟩ := cover x (Finset.mem_range.mp hx)
        exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj⟩, rfl⟩
      · rw [Finset.card_product, Finset.card_range, Finset.card_range]
        omega
    refine ⟨((List.range C.length).filter (· ∈ I)).map (fun i => C.getD i []), ?_, fun x hx => ?_⟩
    · conv_rhs => rw [← all]
      exact List.filter_sublist.map _
    · obtain ⟨i, hi, j, hj, hx⟩ := cover x hx
      have hm := Finset.mem_range.mp (hI hi)
      refine ⟨_, ⟨List.mem_map.mpr ⟨i, by simp [hi, hm], rfl⟩,
        (mem_set_iff hw hm).mpr ⟨j, hj, hx⟩⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
      have hk' : k ∈ I := by simpa using (List.mem_filter.mp hk).2
      obtain ⟨l, hl, hx'⟩ := (mem_set_iff hw (Finset.mem_range.mp (hI hk'))).mp hxs
      have mem {i j : ℕ} (hi : i ∈ I) (hj : j < 3) : (i, j) ∈ (I ×ˢ Finset.range 3 : Finset _) :=
        Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj⟩
      rw [(Prod.mk.inj (inj (mem hk' hl) (mem hi hj) (hx'.trans hx.symm))).1]

/-! ### Polynomial time -/

/-- Instances of EXACT COVER BY 3-SETS. -/
private abbrev Source := ℕ × List (List ℕ)

/-- A list that is empty exactly when the instance is well formed and has at least `q` sets
(`flaws_eq_nil`). -/
private def flaws (p : Source) : List ℕ :=
  (if p.1 < p.2.length + 1 then [] else [0]) ++ p.2.flatMap fun s =>
    (if s.length = 3 then [] else [0]) ++ s.flatMap fun x =>
      (if x < 3 * p.1 then [] else [0]) ++
        if (s.flatMap fun y => if x = y then [y] else []).length = 1 then [] else [0]

private theorem flaws_eq_nil {p : Source} :
    flaws p = [] ↔ p.1 ≤ p.2.length ∧ ExactCoverBy3Sets.WellFormed p := by
  have test (c : Prop) [Decidable c] : (if c then ([] : List ℕ) else [0]) = [] ↔ c := by
    split <;> simp_all
  have count (s : List ℕ) (x : ℕ) :
      (s.flatMap fun y => if x = y then [y] else []).length = s.count x := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
      by_cases h : x = a
      · simp [h, Nat.add_comm]
      · simp [h, Ne.symm h]
  simp only [flaws, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, test, count, Nat.lt_succ_iff,
    ExactCoverBy3Sets.WellFormed, List.nodup_iff_count_of_mem]
  exact and_congr_right fun _ => forall₂_congr fun s _ => and_congr_right fun _ => by
    rw [← forall₂_and]
    exact forall₂_congr fun x _ => and_comm

/-- A malformed instance. -/
private def reject : SteinerTreeInstance := (0, [], [], 0)

/-- The reduction on instances. In the first case the minimum is `q`; it bounds the size of the
output for every input. -/
private def target (p : Source) : SteinerTreeInstance :=
  if (flaws p).length = 0 then gadget (min p.1 p.2.length) p.2.length (entry p.2) else reject

open Cslib.Complexity.PolynomialEncoding BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (fst snd snd_fst snd_snd const ite pair comp)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- The first element of a list, with a default value whose encoding is empty. -/
private theorem poly_headD {d : β} (hd : bitEncode d = []) :
    PolyRaw fun l : List β => l.headD d :=
  ⟨firstFrame, polyFirstFrame, by
    rintro (_ | ⟨a, l⟩)
    · exact hd.symm
    · exact firstFrame_delimit _ _⟩

private theorem poly_entry : PolyRaw fun p : List (List ℕ) × ℕ × ℕ => entry p.1 p.2.1 p.2.2 := by
  have row : PolyRaw fun p : List (List ℕ) × ℕ × ℕ => ((p.1.drop p.2.1).take 1).headD [] :=
    ((fst.pair snd_fst).comp PolyRaw.dropTakeOne).comp (poly_headD rfl)
  exact ((row.pair snd_snd).comp PolyRaw.dropTakeOne).comp (poly_headD rfl)

private theorem poly_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem poly_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem poly_flaws : PolyRaw flaws := by
  have flag {γ : Type} [BitstringEncoding γ] {t : γ → Bool} (ht : PolyRaw t) :
      PolyRaw fun a => if t a then ([] : List ℕ) else [0] := ht.ite PolyRaw.nil (const _)
  let R := (Source × List ℕ) × ℕ
  have hx : PolyRaw fun p : R => p.2 := snd
  have hs : PolyRaw fun p : R => p.1.2 := fst.comp snd
  have hq : PolyRaw fun p : R => p.1.1.1 := (fst.comp fst).comp fst
  have same : PolyRaw fun p : R => p.1.2.flatMap fun y => if p.2 = y then [y] else [] := by
    refine PolyRaw.listFlatMap (f := fun (p : R) y => if p.2 = y then [y] else []) hs ?_
    simpa only [decide_eq_true_eq] using (poly_eq (fst.comp hx) snd).ite snd.singleton PolyRaw.nil
  have members := PolyRaw.listFlatMap (h := fun p : Source × List ℕ => p.2)
    (f := fun p x => (if x < 3 * p.1.1 then [] else [0]) ++
      if (p.2.flatMap fun y => if x = y then [y] else []).length = 1 then [] else [0]) snd (by
    simpa only [decide_eq_true_eq] using
      (flag (poly_lt hx ((const 3).natMul hq))).append
        (flag (poly_eq (same.comp PolyRaw.length) (const 1))))
  have sets := PolyRaw.listFlatMap (h := fun p : Source => p.2)
    (f := fun p s => (if s.length = 3 then [] else [0]) ++ s.flatMap fun x =>
      (if x < 3 * p.1 then [] else [0]) ++
        if (s.flatMap fun y => if x = y then [y] else []).length = 1 then [] else [0]) snd (by
    simpa only [decide_eq_true_eq] using
      (flag (poly_eq (snd.comp PolyRaw.length) (const 3))).append members)
  unfold flaws
  simpa only [decide_eq_true_eq] using
    (flag (poly_lt fst ((snd.comp PolyRaw.length).comp PolyRaw.succ))).append sets

private theorem poly_route : PolyRaw fun p : Source × ℕ =>
    route p.1.1 p.1.2.length (entry p.1.2) p.2 := by
  have hq : PolyRaw fun p : Source × ℕ => 3 * p.1.1 := (const 3).natMul (fst.comp fst)
  have hm : PolyRaw fun p : Source × ℕ => p.1.2.length := (fst.comp snd).comp PolyRaw.length
  have bound (k : ℕ) : PolyRaw fun p : Source × ℕ => 3 * p.1.1 + k * p.1.2.length + 2 :=
    (hq.natAdd ((const k).natMul hm)).natAdd (const 2)
  have idx (k : ℕ) := snd.natSub (bound k)
  have low (k : ℕ) : PolyRaw fun p : Source × ℕ =>
      3 * p.1.1 + (p.2 - (3 * p.1.1 + k * p.1.2.length + 2)) + 1 := (hq.natAdd (idx k)).comp .succ
  have mid (k : ℕ) : PolyRaw fun p : Source × ℕ =>
      3 * p.1.1 + p.1.2.length + (p.2 - (3 * p.1.1 + k * p.1.2.length + 2)) + 1 :=
    ((hq.natAdd hm).natAdd (idx k)).comp .succ
  have high (j k : ℕ) : PolyRaw fun p : Source × ℕ =>
      3 * p.1.1 + j * p.1.2.length + (p.2 - (3 * p.1.1 + k * p.1.2.length + 2)) + 1 :=
    ((hq.natAdd ((const j).natMul hm)).natAdd (idx k)).comp .succ
  have leaf (j k : ℕ) : PolyRaw fun p : Source × ℕ =>
      entry p.1.2 (p.2 - (3 * p.1.1 + k * p.1.2.length + 2)) j + 1 :=
    (((fst.comp snd).pair ((idx k).pair (const j))).comp poly_entry).comp .succ
  have test (k : ℕ) := poly_lt snd (bound k)
  have pred : PolyRaw fun p : Source × ℕ => p.2 - 1 := snd.natSub (const 1)
  unfold route
  simpa only [decide_eq_true_eq] using (test 3).ite pred.singleton <|
    (test 4).ite ((low 3).cons ((const 0).cons (high 3 3).singleton)) <|
    (test 5).ite ((mid 4).cons ((high 3 4).cons (high 2 4).singleton)) <|
    (test 6).ite ((leaf 0 5).cons ((const 0).cons (low 5).singleton)) <|
    (test 7).ite ((leaf 1 6).cons ((const 0).cons ((high 3 6).cons (mid 6).singleton)))
      ((leaf 2 7).cons ((const 0).cons ((high 3 7).cons (high 2 7).singleton)))

-- Without this, unification unfolds these definitions in the compositions below and times out.
attribute [local irreducible] entry route meet

private theorem poly_meet : PolyRaw fun x : Source × ℕ × ℕ =>
    meet x.1.1 x.1.2.length (entry x.1.2) x.2.1 x.2.2 := by
  have left : PolyRaw fun x : Source × ℕ × ℕ => route x.1.1 x.1.2.length (entry x.1.2) x.2.1 :=
    (fst.pair snd_fst).comp poly_route
  have right : PolyRaw fun y : (Source × ℕ × ℕ) × ℕ =>
      route y.1.1.1 y.1.1.2.length (entry y.1.1.2) y.1.2.2 :=
    fst.comp ((fst.pair snd_snd).comp poly_route)
  have same : PolyRaw fun y : ((Source × ℕ × ℕ) × ℕ) × ℕ =>
      if y.1.2 = y.2 then [y.1.2] else [] := by
    simpa only [decide_eq_true_eq] using
      (poly_eq (fst.comp snd) snd).ite (fst.comp snd).singleton PolyRaw.nil
  unfold meet
  exact PolyRaw.listFlatMap (f := fun x z =>
    (route x.1.1 x.1.2.length (entry x.1.2) x.2.2).flatMap fun w => if z = w then [z] else []) left
      (PolyRaw.listFlatMap (f := fun y w => if y.2 = w then [y.2] else []) right same)

private theorem poly_edgeList : PolyRaw fun x : Source × List ℕ =>
    edgeList x.1.1 x.1.2.length (entry x.1.2) x.2 := by
  have pairs : PolyRaw fun x : Source × List ℕ => x.2.product x.2 :=
    PolyRaw.listFlatMap (f := fun x a => x.2.map (Prod.mk a)) snd
      (PolyRaw.listMap (f := fun y b => (y.2, b)) (fst.comp snd) ((fst.comp snd).pair snd))
  have shared : PolyRaw fun y : (Source × List ℕ) × ℕ × ℕ =>
      meet y.1.1.1 y.1.1.2.length (entry y.1.1.2) y.2.1 y.2.2 :=
    ((fst.comp fst).pair snd).comp poly_meet
  have size : PolyRaw fun y : (Source × List ℕ) × ℕ × ℕ =>
      (meet y.1.1.1 y.1.1.2.length (entry y.1.1.2) y.2.1 y.2.2).length :=
    shared.comp PolyRaw.length
  have order : PolyRaw fun y : (Source × List ℕ) × ℕ × ℕ => decide (y.2.1 < y.2.2) :=
    poly_lt snd_fst snd_snd
  have edge : PolyRaw fun y : (Source × List ℕ) × ℕ × ℕ => if decide (y.2.1 < y.2.2) &&
      decide (0 < (meet y.1.1.1 y.1.1.2.length (entry y.1.1.2) y.2.1 y.2.2).length) then
        [(y.2.1, y.2.2, 1)] else [] :=
    (PolyRaw.boolOp (· && ·) order (poly_lt (const 0) size)).ite
      (snd_fst.pair (snd_snd.pair (const 1))).singleton PolyRaw.nil
  refine (PolyRaw.listFlatMap (f := fun x y => if decide (y.1 < y.2) &&
    decide (0 < (meet x.1.1 x.1.2.length (entry x.1.2) y.1 y.2).length) then
      [(y.1, y.2, 1)] else []) pairs edge).congr fun x => ?_
  rw [edgeList, List.filterMap_eq_flatMap_toList]
  refine List.flatMap_congr fun y _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

private theorem poly_gadget : PolyRaw fun p : Source =>
    gadget (min p.1 p.2.length) p.2.length (entry p.2) := by
  have hm : PolyRaw fun p : Source => p.2.length := snd.comp PolyRaw.length
  have hq : PolyRaw fun p : Source => min p.1 p.2.length := by
    refine ((poly_lt fst hm).ite fst hm).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  have total (j k : ℕ) : PolyRaw fun p : Source => 3 * min p.1 p.2.length + j * p.2.length + k :=
    (((const 3).natMul hq).natAdd ((const j).natMul hm)).natAdd (const k)
  have verts (j k : ℕ) : PolyRaw fun p : Source =>
      List.range (3 * min p.1 p.2.length + j * p.2.length + k) :=
    PolyRaw.range (total j k) (Polynomial.C (3 + j) * Polynomial.X + Polynomial.C k) fun p => by
      have small : p.2.length ≤ (bitEncode p).length := by
        have := PolyRaw.length_le_encode_list p.2
        rw [PolyRaw.encode_prod, List.length_append]
        omega
      have := Nat.mul_le_mul_left (3 + j) small
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Nat.add_mul] at this ⊢
      omega
  have edges : PolyRaw fun p : Source => edgeList (min p.1 p.2.length) p.2.length (entry p.2)
      (List.range (3 * min p.1 p.2.length + 8 * p.2.length + 2)) :=
    ((hq.pair snd).pair (verts 8 2)).comp poly_edgeList
  exact (total 8 2).pair (edges.pair ((verts 3 2).pair
    ((((const 4).natMul hq).natAdd ((const 5).natMul hm)).natAdd (const 1))))

private theorem poly_target : PolyRaw target := by
  unfold target
  simpa only [decide_eq_true_eq] using
    (poly_eq (poly_flaws.comp PolyRaw.length) (const 0)).ite poly_gadget (const reject)

/-! ### The reduction -/

private theorem wellFormed_gadget {q m : ℕ} {e : ℕ → ℕ → ℕ}
    (he : ∀ i < m, ∀ j < 3, e i j < 3 * q) : WellFormed (gadget q m e) := by
  have edge {x : ℕ × ℕ × ℕ} (hx : x ∈ (gadget q m e).2.1) :
      x.1 < x.2.1 ∧ x.2.1 < 3 * q + 8 * m + 2 ∧ x.2.2 = 1 := by
    obtain ⟨-, h₂, h₃, h₄, -⟩ := mem_edgeList.mp hx
    exact ⟨h₃, List.mem_range.mp h₂, h₄⟩
  refine ⟨⟨nodup_edgeList, fun x hx => ?_, ?_, List.nodup_range, fun t ht => ?_⟩, unit_edgeList,
    isUndirectedPathGraph_gadget he, Nat.succ_pos _, Nat.succ_pos _⟩
  · obtain ⟨h₁, h₂, h₃⟩ := edge hx
    exact ⟨h₁.trans h₂, h₂, h₁.ne, by omega⟩
  · rintro ⟨a, b, w⟩ hx ⟨c, d, w'⟩ hy h
    obtain ⟨h₁, -, h₃⟩ := edge hx
    obtain ⟨h₁', -, h₃'⟩ := edge hy
    simp only [Prod.mk.injEq] at *
    omega
  · have := List.mem_range.mp ht
    change t < 3 * q + 8 * m + 2
    omega

private theorem feasible_iff {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    SteinerTreeFeasible (gadget q C.length (entry C)) ↔ ExactCoverBy3SetsFeasible (q, C) := by
  rw [exactCover_iff hw]
  refine ⟨cover_of_feasible (entry_lt hw), ?_⟩
  rintro ⟨I, hI, hc, cover⟩
  exact feasible_of_cover hI hc cover

private theorem le_of_exactCover {q : ℕ} {C : List (List ℕ)}
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) (h : ExactCoverBy3SetsFeasible (q, C)) :
    q ≤ C.length := by
  classical
  obtain ⟨I, hI, -, cover⟩ := (exactCover_iff hw).mp h
  have sub : Finset.range (3 * q) ⊆
      (I ×ˢ Finset.range 3).image fun p => entry C p.1 p.2 := fun x hx => by
    obtain ⟨i, hi, j, hj, h⟩ := cover x (Finset.mem_range.mp hx)
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr hj⟩, h⟩
  have h₁ := (Finset.card_le_card sub).trans Finset.card_image_le
  have h₂ := Finset.card_le_card hI
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h₁
  rw [Finset.card_range] at h₂
  omega

private theorem target_correct (p : Source) :
    (ExactCoverBy3Sets.WellFormed p ∧ ExactCoverBy3SetsFeasible p) ↔
      WellFormed (target p) ∧ SteinerTreeFeasible (target p) := by
  by_cases h : (flaws p).length = 0
  · obtain ⟨hq, hw⟩ := flaws_eq_nil.mp (List.length_eq_zero_iff.mp h)
    rw [target, ite_eq_left h, min_eq_left hq, and_iff_right hw, feasible_iff hw,
      and_iff_right (wellFormed_gadget (entry_lt hw))]
  · rw [target, ite_eq_right h]
    refine iff_of_false (fun ⟨hw, hf⟩ => h ?_) fun ⟨hw, _⟩ => (Nat.lt_irrefl 0) hw.2.2.2.1
    rw [flaws_eq_nil.mpr ⟨le_of_exactCover hw hf, hw⟩, List.length_nil]

private theorem exactCover_polyManyOneRed : Cslib.Complexity.PolyManyOneRed
    ExactCoverBy3Sets.exactCoverBy3SetsDec steinerTreeUndirectedPathGraphsDec := by
  classical
  have canonical : PolyCanonical Source :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have decodable : PolyDecodable Source :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have poly := MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
    (PolyRaw.decodeElim canonical decodable poly_target reject)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ⟨fun x => bitEncode ((bitDecode (α := Source) x).elim reject target), poly, fun x => ?_⟩
  rw [ExactCoverBy3Sets.exactCoverBy3SetsDec, steinerTreeUndirectedPathGraphsDec,
    bitDecode_bitEncode]
  cases bitDecode (α := Source) x with
  | none => exact (decide_eq_false fun h => (Nat.lt_irrefl 0) h.1.2.2.2.1).symm
  | some p => exact decide_eq_decide.mpr (target_correct p)

/-- **SAT reduces to STEINER TREE IN GRAPHS (unit weights) for undirected path graphs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: de Figueiredo, de Melo, Sasaki and Silva (2022), Corollary
5. -/
public theorem satDec_polyManyOneRed_steinerTreeUndirectedPathGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeUndirectedPathGraphsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets exactCover_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeUndirectedPathGraphs
