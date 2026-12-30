/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Push

@[expose] public section

section
namespace MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted

/-!
# Edge coloring landmarks

Records Vizing and König edge-coloring theorems.
-/

-- `IsProperEdgeColoring`, `IsProperSym2Coloring`, and the bridge/mono lemmas
-- are imported from `EdgeColoring` in the same namespace.

/-- Colors missing at a vertex. -/
private noncomputable def missingColors {V K : Type*} [Fintype K] [DecidableEq K]
    (G : _root_.SimpleGraph V)
    (c : Sym2 V → K) (u : V) : Finset K := by
  classical
  exact Finset.univ.filter (fun i => ∀ (y : V), G.Adj u y → c s(u, y) ≠ i)

private theorem mem_missingColors_iff {V K : Type*} [Fintype K] [DecidableEq K]
    {G : _root_.SimpleGraph V}
    {c : Sym2 V → K} {u : V} {i : K} :
    i ∈ missingColors G c u ↔ ∀ (y : V), G.Adj u y → c s(u, y) ≠ i := by
  classical
  simp [missingColors]

/-- Kempe swap: swap colors α β on pairs fully inside S. -/
private noncomputable def kempeSwap {V K : Type*} [DecidableEq K]
    (c : Sym2 V → K) (α β : K) (S : Set V) : Sym2 V → K :=
  open Classical in
  fun e => if ∀ x ∈ e, x ∈ S then Equiv.swap α β (c e) else c e

/-- The permutation of colors by which the Kempe swap of `α` and `β` on `S` acts at the vertex `x`:
the transposition of `α` and `β` if `x ∈ S`, and the identity otherwise. -/
private noncomputable def kempePerm {V K : Type*} [DecidableEq K]
    (α β : K) (S : Set V) (x : V) : Equiv.Perm K :=
  open Classical in
  if x ∈ S then Equiv.swap α β else Equiv.refl K

/-- If `S` is closed under the edges of `G` that `c` colors `α` or `β`, then the Kempe swap on `S`
changes the color of every edge `xy` of `G` by the permutation `kempePerm α β S x`. -/
private theorem kempeSwap_apply {V K : Type*} [DecidableEq K]
    {G : _root_.SimpleGraph V} {c : Sym2 V → K} {α β : K} {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → G.Adj x y → (c s(x, y) = α ∨ c s(x, y) = β) → y ∈ S)
    {x y : V} (h : G.Adj x y) :
    kempeSwap c α β S s(x, y) = kempePerm α β S x (c s(x, y)) := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp [kempeSwap, kempePerm, hx, hy]
    · simpa [kempeSwap, kempePerm, hx, hy] using (Equiv.swap_apply_of_ne_of_ne
        (fun h' => hy (hclosed hx h (.inl h'))) fun h' => hy (hclosed hx h (.inr h'))).symm
  · simp [kempeSwap, kempePerm, hx]

private theorem isProperSym2Coloring_kempeSwap {V K : Type*} [DecidableEq K]
    {G : _root_.SimpleGraph V} {c : Sym2 V → K} (hc : IsProperSym2Coloring G c)
    {α β : K} {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → G.Adj x y → (c s(x, y) = α ∨ c s(x, y) = β) → y ∈ S) :
    IsProperSym2Coloring G (kempeSwap c α β S) := by
  intro x y z hxy hxz hne
  rw [kempeSwap_apply hclosed hxy, kempeSwap_apply hclosed hxz]
  exact (kempePerm α β S x).injective.ne (hc hxy hxz hne)

private theorem missingColors_kempeSwap {V K : Type*} [Fintype K] [DecidableEq K]
    {G : _root_.SimpleGraph V} {c : Sym2 V → K}
    {α β : K} {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → G.Adj x y → (c s(x, y) = α ∨ c s(x, y) = β) → y ∈ S)
    (x : V) :
    missingColors G (kempeSwap c α β S) x =
      (missingColors G c x).map (kempePerm α β S x).toEmbedding := by
  ext i
  simp only [Finset.mem_map_equiv, mem_missingColors_iff]
  refine forall₂_congr fun y hy => ?_
  rw [kempeSwap_apply hclosed hy, ne_eq, ← Equiv.eq_symm_apply]

/-- If `V` is finite and `c` is a proper coloring of `G`, then the edges of `G` at `x` use exactly
`G.degree x` colors. -/
private theorem card_image_color_neighborFinset {V K : Type*} [Fintype V] [DecidableEq K]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) (x : V) :
    ((G.neighborFinset x).image fun y => c s(x, y)).card = G.degree x :=
  Finset.card_image_of_injOn fun a ha b hb hab => by
    by_contra hne
    exact hc ((G.mem_neighborFinset x a).mp ha) ((G.mem_neighborFinset x b).mp hb) hne hab

/-- If `V` and `K` are finite and `c` is a proper coloring of `G`, then the number of colors missing
at `u` plus the degree of `u` is the number of colors. -/
private theorem card_missingColors_add_degree {V K : Type*} [Fintype K] [DecidableEq K]
    [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) (u : V) :
    (missingColors G c u).card + G.degree u = Fintype.card K := by
  rw [← card_image_color_neighborFinset hc u, ← Finset.card_compl_add_card]
  congr 2
  ext i
  simp [mem_missingColors_iff]

/-- Let `V` be finite. If `v` is a neighbor of `u` in `G`, and the neighbors of `u` in `H` are its
neighbors in `G` other than `v`, then the degree of `u` in `H` is one less than in `G`. -/
private theorem degree_add_one_of_adj_iff {V : Type*} [Fintype V]
    {G H : _root_.SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v : V} (h : G.Adj u v) (hH : ∀ w, H.Adj u w ↔ w ≠ v ∧ G.Adj u w) :
    H.degree u + 1 = G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
    ← Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr h)]
  congr 2
  ext w
  simp [hH]

private theorem degree_deleteIncidenceSet_add_one {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {v u : V} [DecidableRel (G.deleteIncidenceSet v).Adj] (h : G.Adj v u) :
    (G.deleteIncidenceSet v).degree u + 1 = G.degree u :=
  degree_add_one_of_adj_iff h.symm fun w => by
    simp [SimpleGraph.deleteIncidenceSet_adj, h.ne', and_comm]

private theorem degree_add_one_le_of_adj_of_not_adj {V : Type*} [Fintype V]
    {G H : _root_.SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H ≤ G) {u y : V} (hadj : G.Adj u y) (hnot : ¬ H.Adj u y) :
    H.degree u + 1 ≤ G.degree u := by
  have hsub : H.neighborFinset u ⊆ G.neighborFinset u := fun w => by simpa using @hle u w
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hsub).mpr ⟨y, by simp [hadj, hnot]⟩)

private theorem card_filter_degree_le_one_le_two_of_connected
    {W : Type*} [Fintype W]
    {Γ : _root_.SimpleGraph W} [DecidableRel Γ.Adj]
    (hconn : Γ.Connected) (hdeg : ∀ x, Γ.degree x ≤ 2) :
    (Finset.univ.filter (fun x => Γ.degree x ≤ 1)).card ≤ 2 := by
  classical
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hcard
  have hsum : ∑ x : W, (Γ.degree x + if Γ.degree x ≤ 1 then 1 else 0) ≤ ∑ _x : W, 2 :=
    Finset.sum_le_sum fun x _ => by have := hdeg x; split_ifs <;> omega
  rw [Finset.sum_add_distrib, Γ.sum_degrees_eq_twice_card_edges, ← Finset.card_filter,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- In a graph of maximum degree 2, a set of pairwise reachable vertices
of degree at most 1 has at most 2 elements. -/
private theorem card_le_two_of_forall_reachable_of_degree_le_one
    {V : Type*} [Fintype V]
    {Γ : _root_.SimpleGraph V} [DecidableRel Γ.Adj]
    (hdeg : ∀ x, Γ.degree x ≤ 2)
    {A : Finset V} (hA1 : ∀ a ∈ A, Γ.degree a ≤ 1)
    (hAreach : ∀ a ∈ A, ∀ b ∈ A, Γ.Reachable a b) :
    A.card ≤ 2 := by
  classical
  obtain rfl | ⟨a₀, ha₀⟩ := A.eq_empty_or_nonempty
  · simp
  let C : Γ.ConnectedComponent := Γ.connectedComponentMk a₀
  have hdegC (x : C.supp) : (Γ.induce C.supp).degree x = Γ.degree x :=
    SimpleGraph.degree_induce_of_neighborSet_subset fun w hw => C.mem_supp_of_adj_mem_supp x.2 hw
  rw [← Finset.subtype_map_of_mem (p := (· ∈ C.supp)) fun a ha =>
    SimpleGraph.ConnectedComponent.sound (hAreach a ha a₀ ha₀), Finset.card_map]
  refine (Finset.card_le_card fun x hx => ?_).trans
    (card_filter_degree_le_one_le_two_of_connected (Γ := Γ.induce C.supp)
      C.connected_toSimpleGraph fun x => (hdegC x).trans_le (hdeg x))
  simpa [hdegC] using hA1 x (Finset.mem_subtype.mp hx)

/-- In a graph of maximum degree 2, an odd set of vertices of degree at most 1
contains a vertex reachable from no other element of the set. -/
private theorem exists_mem_forall_reachable_eq_of_odd_card
    {V : Type*} [Fintype V]
    {Γ : _root_.SimpleGraph V} [DecidableRel Γ.Adj]
    (hdeg : ∀ x, Γ.degree x ≤ 2)
    {A : Finset V} (hA1 : ∀ a ∈ A, Γ.degree a ≤ 1)
    (hodd : Odd A.card) :
    ∃ w ∈ A, ∀ a ∈ A, Γ.Reachable w a → a = w := by
  classical
  rw [Finset.card_eq_sum_card_image Γ.connectedComponentMk, Finset.odd_sum_iff_odd_card_odd] at hodd
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hodd.pos
  have hC1 : (A.filter (Γ.connectedComponentMk · = C)).card = 1 := by
    obtain ⟨n, hn⟩ : Odd (A.filter (Γ.connectedComponentMk · = C)).card :=
      (Finset.mem_filter.mp hC).2
    have : (A.filter (Γ.connectedComponentMk · = C)).card ≤ 2 :=
      card_le_two_of_forall_reachable_of_degree_le_one hdeg
        (fun a ha => hA1 a (Finset.mem_filter.mp ha).1) fun a ha b hb =>
          C.reachable_of_mem_supp (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hC1
  obtain ⟨hwC, huniq⟩ := Finset.eq_singleton_iff_unique_mem.mp hw
  rw [Finset.mem_filter] at hwC
  exact ⟨w, hwC.1, fun a ha hwa => huniq a <| Finset.mem_filter.mpr
    ⟨ha, (SimpleGraph.ConnectedComponent.sound hwa.symm).trans hwC.2⟩⟩

/-- Let `K` be a finite set of at least `N.card` colors, and let the sizes of the sets `D u` with
`u ∈ N` add up to one less than `2 * N.card`. Then some color lies in `D u` for exactly one `u ∈ N`,
or some color lies in `D u` for an odd number of `u ∈ N` and some color for none. -/
private theorem exists_singleton_or_odd_and_empty
    {V K : Type*} [Fintype K] [DecidableEq K]
    {N : Finset V} {D : V → Finset K}
    (hsum : (∑ u ∈ N, (D u).card) + 1 = 2 * N.card)
    (hle : N.card ≤ Fintype.card K) :
    (∃ γ w, N.filter (fun u => γ ∈ D u) = {w}) ∨
    (∃ α β, Odd (N.filter (fun u => α ∈ D u)).card ∧ N.filter (fun u => β ∈ D u) = ∅) := by
  have h : ∑ u ∈ N, (D u).card = ∑ γ, (N.filter fun u => γ ∈ D u).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (u : V) (γ : K) => γ ∈ D u) (s := N) (t := Finset.univ)
  have hodd : Odd (∑ γ, (N.filter fun u => γ ∈ D u).card) := ⟨N.card - 1, by omega⟩
  obtain ⟨α, hα⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd _).mp hodd).pos
  obtain ⟨β, hβ⟩ : ∃ β, (N.filter fun u => β ∈ D u).card ≤ 1 := by
    by_contra! hcon
    have hbound := Finset.card_nsmul_le_sum Finset.univ _ 2 fun γ _ => hcon γ
    rw [← h, Finset.card_univ, smul_eq_mul] at hbound
    omega
  obtain hβ | hβ := Nat.le_one_iff_eq_zero_or_eq_one.mp hβ
  · exact .inr ⟨α, β, (Finset.mem_filter.mp hα).2, Finset.card_eq_zero.mp hβ⟩
  · exact .inl ⟨β, Finset.card_eq_one.mp hβ⟩

/-- The subgraph of `G` formed by edges colored `α` or `β`. -/
private def kempeGraph {V K : Type*} [DecidableEq K]
    (G : _root_.SimpleGraph V) (c : Sym2 V → K) (α β : K) : _root_.SimpleGraph V :=
  G.deleteEdges { e | c e ≠ α ∧ c e ≠ β }

private theorem kempeGraph_adj {V K : Type*} [DecidableEq K]
    {G : _root_.SimpleGraph V} {c : Sym2 V → K} {α β : K} {x y : V} :
    (kempeGraph G c α β).Adj x y ↔ G.Adj x y ∧ (c s(x, y) = α ∨ c s(x, y) = β) := by
  simp [kempeGraph, SimpleGraph.deleteEdges_adj]
  tauto

private theorem kempeGraph_le {V K : Type*} [DecidableEq K]
    {G : _root_.SimpleGraph V} {c : Sym2 V → K} {α β : K} :
    kempeGraph G c α β ≤ G :=
  SimpleGraph.deleteEdges_le _

/-- If `V` is finite, `c` is a proper coloring of `G`, and the finite set `T` contains each of the
colors `α` and `β` that `c` gives to some edge of `G` at `x`, then the Kempe-degree of `x` is at
most the size of `T`. -/
private theorem kempeGraph_degree_le_card {V K : Type*} [Fintype V] [DecidableEq K]
    {G : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) {α β : K}
    [DecidableRel (kempeGraph G c α β).Adj] {x : V} {T : Finset K}
    (hT : ∀ y, G.Adj x y → c s(x, y) = α ∨ c s(x, y) = β → c s(x, y) ∈ T) :
    (kempeGraph G c α β).degree x ≤ T.card := by
  rw [← card_image_color_neighborFinset (hc.mono kempeGraph_le)]
  refine Finset.card_le_card (Finset.image_subset_iff.mpr fun y hy => ?_)
  obtain ⟨hxy, hcol⟩ := kempeGraph_adj.mp ((SimpleGraph.mem_neighborFinset _ x y).mp hy)
  exact hT y hxy hcol

/-- If `V` is finite and `c` is a proper coloring of `G`, then every vertex has Kempe-degree at
most 2. -/
private theorem kempeGraph_degree_le_two {V K : Type*} [Fintype V] [DecidableEq K]
    {G : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) (α β : K)
    [DecidableRel (kempeGraph G c α β).Adj] (x : V) :
    (kempeGraph G c α β).degree x ≤ 2 :=
  (kempeGraph_degree_le_card hc (T := {α, β}) (by simp)).trans Finset.card_le_two

/-- If `V` and `K` are finite and `c` is a proper coloring of `G`, then a vertex missing `α` has
Kempe-degree at most 1. -/
private theorem kempeGraph_degree_le_one_of_mem_missingColors {V K : Type*} [Fintype V]
    [Fintype K] [DecidableEq K]
    {G : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G c) {α β : K}
    [DecidableRel (kempeGraph G c α β).Adj] {x : V}
    (hx : α ∈ missingColors G c x) :
    (kempeGraph G c α β).degree x ≤ 1 :=
  kempeGraph_degree_le_card hc (T := {β}) fun y hxy hcol =>
    Finset.mem_singleton.mpr (hcol.resolve_left (mem_missingColors_iff.mp hx y hxy))

/-- Kempe step: let `V` be finite, let `K` be a finite set of at least `N.card` colors, let `c` be a
proper coloring of `G'`, let each set `D u` with `u ∈ N` consist of colors missing at `u`, and let
the sizes of these sets add up to one less than `2 * N.card`. Then `G'` has a proper coloring `c'`
and, for `u ∈ N`, sets `D' u` of colors missing at `u` under `c'`, of the same sizes as the `D u`,
such that some color lies in `D' u` for exactly one `u ∈ N`. -/
private theorem exists_recoloring_singleton
    {V K : Type*} [Finite V] [Fintype K] [DecidableEq K]
    {G' : _root_.SimpleGraph V}
    {c : Sym2 V → K} (hc : IsProperSym2Coloring G' c)
    {N : Finset V} {D : V → Finset K}
    (hDsub : ∀ u ∈ N, D u ⊆ missingColors G' c u)
    (hsum : (∑ u ∈ N, (D u).card) + 1 = 2 * N.card)
    (hle : N.card ≤ Fintype.card K) :
    ∃ (c' : Sym2 V → K) (D' : V → Finset K) (γ : K) (w : V),
      IsProperSym2Coloring G' c' ∧
      (∀ u ∈ N, D' u ⊆ missingColors G' c' u ∧ (D' u).card = (D u).card) ∧
      N.filter (fun u => γ ∈ D' u) = {w} := by
  classical
  obtain ⟨γ, w, h⟩ | ⟨α, β, hodd, hempty⟩ := exists_singleton_or_odd_and_empty hsum hle
  · exact ⟨c, D, γ, w, hc, fun u hu => ⟨hDsub u hu, rfl⟩, h⟩
  have := Fintype.ofFinite V
  -- Swap `α` and `β` on the Kempe component of a vertex `w` that is alone in it with `α ∈ D w`.
  obtain ⟨w, hw, huniq⟩ := exists_mem_forall_reachable_eq_of_odd_card
    (kempeGraph_degree_le_two hc α β) (fun a ha => by
      rw [Finset.mem_filter] at ha
      exact kempeGraph_degree_le_one_of_mem_missingColors hc (hDsub a ha.1 ha.2)) hodd
  rw [Finset.mem_filter] at hw
  let S : Set V := {y | (kempeGraph G' c α β).Reachable w y}
  have hclosed : ∀ {x y : V}, x ∈ S → G'.Adj x y → (c s(x, y) = α ∨ c s(x, y) = β) → y ∈ S :=
    fun hx hxy hcol =>
      SimpleGraph.Reachable.trans hx (kempeGraph_adj.mpr ⟨hxy, hcol⟩).reachable
  refine ⟨kempeSwap c α β S, fun u => (D u).map (kempePerm α β S u).toEmbedding, β, w,
    isProperSym2Coloring_kempeSwap hc hclosed, fun u hu => ⟨?_, Finset.card_map _⟩,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun u hu => ?_⟩⟩
  · rw [missingColors_kempeSwap hclosed]
    exact Finset.map_subset_map.mpr (hDsub u hu)
  · have hwS : w ∈ S := SimpleGraph.Reachable.refl w
    simpa [kempePerm, hwS, Finset.mem_map_equiv] using hw
  · rw [Finset.mem_filter, Finset.mem_map_equiv] at hu
    by_cases huS : u ∈ S
    · exact huniq u (by simpa [kempePerm, huS] using hu) huS
    · exact (Finset.filter_eq_empty_iff.mp hempty hu.1 (by simpa [kempePerm, huS] using hu.2)).elim

/-- Gluing a color class back: if `H = G.deleteEdges M` is properly colored with
colors different from `γ`, and no two distinct pairs in `M` share a vertex, then coloring `M` with
`γ` gives a proper coloring of `G`. -/
private theorem isProperSym2Coloring_glue {V K : Type*}
    {G : _root_.SimpleGraph V} {M : Set (Sym2 V)} {γ : K}
    {ψ : Sym2 V → { x : K // x ≠ γ }}
    (hψ : IsProperSym2Coloring (G.deleteEdges M) ψ)
    (hmatch : ∀ {x y z : V}, y ≠ z → s(x, y) ∈ M → s(x, z) ∉ M) :
    open Classical in
    IsProperSym2Coloring G (fun e => if e ∈ M then γ else (ψ e).val) := by
  intro x y z hxy hxz hne
  dsimp only
  split_ifs with h1 h2 h2
  · exact absurd h2 (hmatch hne h1)
  · exact (ψ _).2.symm
  · exact (ψ _).2
  · exact fun h => hψ (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, h1⟩)
      (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, h2⟩) hne (Subtype.ext h)

/-- The edges deleted from `G` in the EFK reduction at `v`: the edges avoiding `v` that `c` colors
`γ`, and the edge `vw`. The reduced graph is `G` without these edges. -/
private def reductionEdges {V K : Type*} (G : _root_.SimpleGraph V) (c : Sym2 V → K) (v w : V)
    (γ : K) : Set (Sym2 V) :=
  { e | (e ∈ (G.deleteIncidenceSet v).edgeSet ∧ c e = γ) ∨ e = s(v, w) }

/-- If `K` is finite, `c` is a proper coloring of `G` minus the edges at `v`, and `γ` is missing at
`w` under `c`, then no two distinct edges deleted in the EFK reduction share a vertex. -/
private theorem reduction_isMatching
    {V K : Type*} [Fintype K] [DecidableEq K]
    {G : _root_.SimpleGraph V}
    {v w : V} {c : Sym2 V → K} {γ : K}
    (hc : IsProperSym2Coloring (G.deleteIncidenceSet v) c)
    (hγ : γ ∈ missingColors (G.deleteIncidenceSet v) c w)
    {x y z : V} (hne : y ≠ z) (hy : s(x, y) ∈ reductionEdges G c v w γ) :
    s(x, z) ∉ reductionEdges G c v w γ := by
  have key {a b : V} (ha : (G.deleteIncidenceSet v).Adj x a ∧ c s(x, a) = γ) :
      s(x, b) ≠ s(v, w) := fun hb => by
    obtain ⟨hx, -⟩ | ⟨hx, -⟩ := Sym2.eq_iff.mp hb
    · exact (SimpleGraph.deleteIncidenceSet_adj.mp ha.1).2.1 hx
    · exact mem_missingColors_iff.mp hγ a (hx ▸ ha.1) (hx ▸ ha.2)
  rintro (hz | hz) <;> obtain hy | hy := hy
  · exact hc hy.1 hz.1 hne (hy.2.trans hz.2.symm)
  · exact key hz hy
  · exact key hy hz
  · exact hne (Sym2.congr_right.mp (hy.trans hz.symm))

/-- If `c` is a proper coloring of `G` minus the edges at `v`, and some color `δ` differs from `γ`,
then the EFK reduced graph minus the edges at `v` has a proper coloring avoiding `γ`. -/
private theorem reduction_coloring
    {V K : Type*}
    {G : _root_.SimpleGraph V}
    {v w : V} {c : Sym2 V → K} {γ : K}
    (hc : IsProperSym2Coloring (G.deleteIncidenceSet v) c)
    {δ : K} (hδ : δ ≠ γ) :
    ∃ ψ : Sym2 V → { x : K // x ≠ γ },
      IsProperSym2Coloring ((G.deleteEdges (reductionEdges G c v w γ)).deleteIncidenceSet v) ψ := by
  classical
  refine ⟨fun e => if h : c e = γ then ⟨δ, hδ⟩ else ⟨c e, h⟩, fun {x y z} hy hz hne => ?_⟩
  have key {y : V}
      (hy : ((G.deleteEdges (reductionEdges G c v w γ)).deleteIncidenceSet v).Adj x y) :
      (G.deleteIncidenceSet v).Adj x y ∧ c s(x, y) ≠ γ := by
    rw [SimpleGraph.deleteIncidenceSet_adj, SimpleGraph.deleteEdges_adj] at hy
    have hxy := SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hy.1.1, hy.2⟩
    exact ⟨hxy, fun h => hy.1.2 (.inl ⟨hxy, h⟩)⟩
  simpa [(key hy).2, (key hz).2] using hc (key hy).1 (key hz).1 hne

/-- If `V` is finite and `w` is a neighbor of `v`, then the degree of `v` in the EFK reduced graph
is one less than in `G`. -/
private theorem reduction_degree_v
    {V K : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} {c : Sym2 V → K} {γ : K} (hw : G.Adj v w)
    [DecidableRel (G.deleteEdges (reductionEdges G c v w γ)).Adj] :
    (G.deleteEdges (reductionEdges G c v w γ)).degree v + 1 = G.degree v :=
  degree_add_one_of_adj_iff hw fun u => by
    simp [reductionEdges, SimpleGraph.deleteIncidenceSet_adj, hw.ne, and_comm]

/-- Let `V` and `K` be finite, let `c` be a proper coloring of `G` minus the edges at `v`, let each
set `D u` with `u` a neighbor of `v` consist of colors missing at `u` under `c`, and let `w` be the
only neighbor of `v` with `γ ∈ D w`. Then, for each neighbor `u` of `v` in the EFK reduced graph,
the degree of `u` there plus the size of `D u` is at most the number of colors. -/
private theorem reduction_degree_le
    {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} {c : Sym2 V → K} {D : V → Finset K} {γ : K}
    (hc : IsProperSym2Coloring (G.deleteIncidenceSet v) c)
    (hDsub : ∀ u ∈ G.neighborFinset v, D u ⊆ missingColors (G.deleteIncidenceSet v) c u)
    (hsingle : (G.neighborFinset v).filter (fun u => γ ∈ D u) = {w})
    [DecidableRel (G.deleteEdges (reductionEdges G c v w γ)).Adj]
    {u : V} (hadj : (G.deleteEdges (reductionEdges G c v w γ)).Adj v u) :
    (G.deleteEdges (reductionEdges G c v w γ)).degree u + (D u).card ≤ Fintype.card K := by
  classical
  obtain ⟨hvu, huM⟩ := SimpleGraph.deleteEdges_adj.mp hadj
  have huN := (G.mem_neighborFinset v u).mpr hvu
  have hmiss := card_missingColors_add_degree hc u
  have hdeg := degree_deleteIncidenceSet_add_one hvu
  by_cases hγ : γ ∈ missingColors (G.deleteIncidenceSet v) c u
  · have hγD : γ ∉ D u := fun h => by
      obtain rfl := Finset.mem_singleton.mp (hsingle ▸ Finset.mem_filter.mpr ⟨huN, h⟩)
      exact huM (.inr rfl)
    have hcard := Finset.card_le_card (Finset.insert_subset hγ (hDsub u huN))
    rw [Finset.card_insert_of_notMem hγD] at hcard
    have := SimpleGraph.degree_le_of_le (v := u)
      (G.deleteEdges_le (reductionEdges G c v w γ))
    omega
  · obtain ⟨y, hy, hyγ⟩ : ∃ y, (G.deleteIncidenceSet v).Adj u y ∧ c s(u, y) = γ := by
      simpa [mem_missingColors_iff] using hγ
    have := degree_add_one_le_of_adj_of_not_adj
      (G.deleteEdges_le (reductionEdges G c v w γ)) (G.deleteIncidenceSet_le v hy)
      fun h => (SimpleGraph.deleteEdges_adj.mp h).2 (.inl ⟨hy, hyγ⟩)
    have := Finset.card_le_card (hDsub u huN)
    omega

/-- EFK step: extend a coloring of `G` minus the edges at `v` to `G`,
using the main lemma at one fewer color. -/
private theorem efk_step
    {V : Type*} [Fintype V]
    {k' : ℕ} (hk' : 1 ≤ k')
    (ih : ∀ (K' : Type) [Fintype K'], Fintype.card K' = k' →
      ∀ {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (v : V),
        (∃ c : Sym2 V → K', IsProperSym2Coloring (G.deleteIncidenceSet v) c) →
        G.degree v ≤ k' →
        (∀ u, G.Adj v u → G.degree u ≤ k') →
        (∀ u1 u2, G.Adj v u1 → G.Adj v u2 → G.degree u1 = k' →
          G.degree u2 = k' → u1 = u2) →
        ∃ c0 : Sym2 V → K', IsProperSym2Coloring G c0)
    {K : Type} [Fintype K] (hK : Fintype.card K = k' + 1)
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (v : V)
    {c : Sym2 V → K} (hc : IsProperSym2Coloring (G.deleteIncidenceSet v) c)
    (hv : G.degree v ≤ k' + 1)
    (hdeg : ∀ u, G.Adj v u → G.degree u ≤ k' + 1)
    (huniq : ∀ u1 u2, G.Adj v u1 → G.Adj v u2 → G.degree u1 = k' + 1 →
      G.degree u2 = k' + 1 → u1 = u2) :
    ∃ c0 : Sym2 V → K, IsProperSym2Coloring G c0 := by
  classical
  by_cases hN : ∃ s, G.Adj v s
  swap
  · have hadj {a b : V} (hab : G.Adj a b) : (G.deleteIncidenceSet v).Adj a b :=
      SimpleGraph.deleteIncidenceSet_adj.mpr
        ⟨hab, fun h => hN ⟨b, h ▸ hab⟩, fun h => hN ⟨a, h ▸ hab.symm⟩⟩
    exact ⟨c, fun h1 h2 => hc (hadj h1) (hadj h2)⟩
  obtain ⟨s, hs, hsmax⟩ : ∃ s, G.Adj v s ∧ ∀ u, G.Adj v u → u ≠ s → G.degree u ≤ k' := by
    by_cases htight : ∃ s, G.Adj v s ∧ G.degree s = k' + 1
    · obtain ⟨s, hs, hsdeg⟩ := htight
      exact ⟨s, hs, fun u hu hne => Nat.le_of_lt_succ <|
        (hdeg u hu).lt_of_ne fun h => hne (huniq u s hu hs h hsdeg)⟩
    · obtain ⟨s, hs⟩ := hN
      exact ⟨s, hs, fun u hu _ => Nat.le_of_lt_succ <|
        (hdeg u hu).lt_of_ne fun h => htight ⟨u, hu, h⟩⟩
  -- Designate one missing color at `s` and two at every other neighbor of `v`.
  have hsize : ∀ u ∈ G.neighborFinset v,
      (if u = s then 1 else 2) ≤ (missingColors (G.deleteIncidenceSet v) c u).card := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    have h1 := card_missingColors_add_degree hc u
    have h2 := degree_deleteIncidenceSet_add_one hu
    have h3 := hdeg u hu
    split_ifs with hus
    · omega
    · have h4 := hsmax u hu hus
      omega
  choose! D hDsub hDcard using fun u hu => Finset.exists_subset_card_eq (hsize u hu)
  have hsum : (∑ u ∈ G.neighborFinset v, (D u).card) + 1 = 2 * (G.neighborFinset v).card :=
    calc
      _ = ∑ u ∈ G.neighborFinset v, ((D u).card + if u = s then 1 else 0) := by
        simp [Finset.sum_add_distrib, hs]
      _ = ∑ _u ∈ G.neighborFinset v, 2 := Finset.sum_congr rfl fun u hu => by
        rw [hDcard u hu]
        split_ifs <;> rfl
      _ = _ := by simp [mul_comm]
  obtain ⟨c', D', γ, w, hc', hD', hsingle⟩ := exists_recoloring_singleton hc hDsub hsum (by
    rw [G.card_neighborFinset_eq_degree]; omega)
  have hw := Finset.mem_filter.mp (hsingle ▸ Finset.mem_singleton_self w)
  obtain ⟨δ, hδ⟩ := Fintype.exists_ne_of_one_lt_card (by omega) γ
  have hle : ∀ u, (G.deleteEdges (reductionEdges G c' v w γ)).Adj v u →
      (G.deleteEdges (reductionEdges G c' v w γ)).degree u + (if u = s then 1 else 2) ≤ k' + 1 := by
    intro u hu
    have huN := (G.mem_neighborFinset v u).mpr (G.deleteEdges_le _ hu)
    rw [← hDcard u huN, ← (hD' u huN).2, ← hK]
    exact reduction_degree_le hc' (fun u hu => (hD' u hu).1) hsingle hu
  have hs' : ∀ u, (G.deleteEdges (reductionEdges G c' v w γ)).Adj v u →
      (G.deleteEdges (reductionEdges G c' v w γ)).degree u = k' → u = s := by
    intro u hu hk
    by_contra hus
    have := hle u hu
    rw [ite_eq_right hus] at this
    omega
  obtain ⟨ψ, hψ⟩ := ih { x : K // x ≠ γ } (by simp [hK]) v (reduction_coloring hc' hδ)
    (by have := reduction_degree_v (c := c') (γ := γ) ((G.mem_neighborFinset v w).mp hw.1); omega)
    (fun u hu => by have := hle u hu; split_ifs at this <;> omega)
    fun u1 u2 h1 h2 e1 e2 => (hs' u1 h1 e1).trans (hs' u2 h2 e2).symm
  exact ⟨fun e => if e ∈ reductionEdges G c' v w γ then γ else (ψ e).val,
    isProperSym2Coloring_glue hψ (reduction_isMatching hc' ((hD' w hw.1).1 hw.2))⟩

/-- EFK main lemma: induction on the number of colors. -/
private theorem efk_main {V : Type*} [Fintype V] (k : ℕ) :
    ∀ (K : Type) [Fintype K], Fintype.card K = k →
    ∀ {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (v : V),
      (∃ c : Sym2 V → K, IsProperSym2Coloring (G.deleteIncidenceSet v) c) →
      G.degree v ≤ k →
      (∀ u, G.Adj v u → G.degree u ≤ k) →
      (∀ u1 u2, G.Adj v u1 → G.Adj v u2 → G.degree u1 = k → G.degree u2 = k →
        u1 = u2) →
      ∃ c0 : Sym2 V → K, IsProperSym2Coloring G c0 := by
  induction k with
  | zero =>
    intro K _ hK G _ v hex _ _ _
    rw [Fintype.card_eq_zero_iff] at hK
    obtain ⟨c, _⟩ := hex
    exact ⟨c, fun {x y z} _ _ _ => hK.elim (c s(x, y))⟩
  | succ k' ih =>
    intro K _ hK G _ v ⟨c, hc⟩ hv hdeg huniq
    obtain rfl | hk' := Nat.eq_zero_or_pos k'
    · refine ⟨c, fun {x y z} hy hz hne => ?_⟩
      -- A vertex with two neighbors is neither `v` nor a neighbor of `v`.
      have hx : 1 < G.degree x := Finset.one_lt_card.mpr
        ⟨y, (G.mem_neighborFinset x y).mpr hy, z, (G.mem_neighborFinset x z).mpr hz, hne⟩
      have hxv : x ≠ v := by rintro rfl; omega
      have hvx : ¬ G.Adj v x := fun h => (hdeg x h).not_gt hx
      exact hc (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hy, hxv, fun h => hvx (h ▸ hy.symm)⟩)
        (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hz, hxv, fun h => hvx (h ▸ hz.symm)⟩) hne
    · exact efk_step hk' ih hK v hc hv hdeg huniq

/-- **Ehrenfeucht–Faber–Kierstead extension lemma.** Let $G$ be a simple graph on a finite vertex
set $V$, let $v \in V$, and let $K$ be a finite set of colors. For a graph $H$ on $V$, call a map
$c$ from the unordered pairs $\{x, y\}$ of elements of $V$ to $K$ a proper coloring of $H$ if
$c(\{x, y\}) \ne c(\{x, z\})$ whenever $xy$ and $xz$ are edges of $H$ with $y \ne z$. Suppose
that the graph $G \setminus E(v)$ obtained from $G$ by deleting the edges at $v$ (keeping every
vertex) has a proper coloring, that $\deg_G(v) \le |K|$, that $\deg_G(u) \le |K|$ for every
neighbor $u$ of $v$, and that at most one neighbor of $v$ has degree exactly $|K|$ in $G$. Then
$G$ itself has a proper coloring.

Source: [A. Ehrenfeucht, V. Faber and H. A. Kierstead, *A new method of proving theorems on
chromatic index*][ehrenfeucht1984new] (not read; unverified). -/
theorem exists_isProperSym2Coloring_of_deleteIncidenceSet {V : Type*} [Fintype V]
    {K : Type} [Fintype K] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (v : V)
    (hc : ∃ c : Sym2 V → K, IsProperSym2Coloring (G.deleteIncidenceSet v) c)
    (hv : G.degree v ≤ Fintype.card K)
    (hdeg : ∀ u, G.Adj v u → G.degree u ≤ Fintype.card K)
    (huniq : ∀ u1 u2, G.Adj v u1 → G.Adj v u2 → G.degree u1 = Fintype.card K →
      G.degree u2 = Fintype.card K → u1 = u2) :
    ∃ c0 : Sym2 V → K, IsProperSym2Coloring G c0 :=
  efk_main _ K rfl v hc hv hdeg huniq

/-- Vizing's theorem for `Sym2` colorings: strong induction on the edge count. -/
private theorem exists_isProperSym2Coloring_of_degree_lt
    {V : Type*} [Fintype V] {K : Type} [Fintype K] [Nonempty K]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u < Fintype.card K) :
    ∃ c : Sym2 V → K, IsProperSym2Coloring G c := by
  classical
  have key : ∀ n : ℕ, ∀ (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → (∀ u, G.degree u < Fintype.card K) →
      ∃ c : Sym2 V → K, IsProperSym2Coloring G c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G _ hcard hdeg
      by_cases hadj : ∃ x y, G.Adj x y
      · obtain ⟨x, y, hxy⟩ := hadj
        have hlt : (G.deleteIncidenceSet x).edgeFinset.card < n := by
          have := (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
          have := G.degree_le_card_edgeFinset x
          rw [G.card_edgeFinset_deleteIncidenceSet x]
          omega
        exact exists_isProperSym2Coloring_of_deleteIncidenceSet x
          (ih _ hlt (G.deleteIncidenceSet x) rfl fun u =>
            (SimpleGraph.degree_le_of_le (G.deleteIncidenceSet_le x)).trans_lt (hdeg u))
          (hdeg x).le (fun u _ => (hdeg u).le) fun u _ _ _ h _ => absurd h (hdeg u).ne
      · exact ⟨fun _ => Classical.arbitrary K, fun h => (hadj ⟨_, _, h⟩).elim⟩
  exact key _ G rfl hdeg

/--
**Vizing's theorem.** Let $G$ be a simple graph on a finite vertex set and let $\Delta$ be its
maximum degree. Then $G$ has a proper edge coloring with $\Delta + 1$ colors: there is an
assignment of colors from $\{0, 1, \dots, \Delta\}$ to the edges of $G$ such that any two
distinct edges sharing a vertex receive different colors.

Proves `Wanted` entry `vizing`.

Source: V. G. Vizing, Diskret. Analiz 3 (1964), 25-30.
-/
theorem vizing :
    ∀ {V : Type*} (G : _root_.SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      ∃ C : G.EdgeLabeling (Fin (G.maxDegree + 1)), IsProperEdgeColoring C := by
  intro V G _ _
  have : Nonempty (Fin (G.maxDegree + 1)) := ⟨0⟩
  have hdeg : ∀ u, G.degree u < Fintype.card (Fin (G.maxDegree + 1)) := by
    intro u
    rw [Fintype.card_fin]
    have hle := SimpleGraph.degree_le_maxDegree G u
    omega
  obtain ⟨c, hc⟩ := exists_isProperSym2Coloring_of_degree_lt (K := Fin (G.maxDegree + 1)) hdeg
  exact ⟨fun e : G.edgeSet => c e.val,
    isProperEdgeColoring_of_isProperSym2Coloring hc⟩

end MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted
end
