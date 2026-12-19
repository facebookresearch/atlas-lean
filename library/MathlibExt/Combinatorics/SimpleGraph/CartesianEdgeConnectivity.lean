/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Tactic.Linarith

/-!
# Edge connectivity of a Cartesian product

Count cut edges once, oriented out of the chosen side. A product cut splits into its row and
column cuts. If each row (or each column) is split, all these fibers contribute. Otherwise
there is a constant row and a constant column; their intersection fixes the same side. On
the opposite side all nonempty fibers are split, supplying the minimum-degree lower bound.
-/

namespace SimpleGraph

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]

private abbrev cost (S : Finset V) := (G.interedges S Sᶜ).card
private abbrev proper (S : Finset V) := S.Nonempty ∧ Sᶜ.Nonempty

/-- **Edge connectivity of a finite graph.** The minimum number of edges from a nonempty
vertex set to its nonempty complement is the edge connectivity. For fewer than two vertices
this natural-number minimum is defined to be zero. On at least two vertices, its agreement with
the definition by deleting edges is `isEdgeConnected_iff_le_edgeCutNumber`.

Source: S. Špacapan, *A characterization of the edge connectivity of direct products of
graphs*, [§1, pp. 2–3](https://arxiv.org/pdf/1208.4995v1#page=2), for the minimum size of a
disconnecting edge set in a connected graph. The cut-side formulation is justified here;
the convention on graphs of order at most one is not stated there. -/
@[expose] public noncomputable def edgeCutNumber {α : Type*} [Finite α]
    (G : SimpleGraph α) : ℕ := by
  classical
  let _ := Fintype.ofFinite α
  exact sInf {k | ∃ S : Finset α, S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.interedges S Sᶜ).card = k}

private lemma edgeCutNumber_eq : G.edgeCutNumber = sInf {k | ∃ S : Finset V,
    S.Nonempty ∧ Sᶜ.Nonempty ∧ (G.interedges S Sᶜ).card = k} := by
  unfold edgeCutNumber
  dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite V) (inferInstance : Fintype V)]
  congr! 8
  · ext j; simp only [mem_compl]
  · congr 1; ext v; simp only [mem_interedges_iff, mem_compl]

private lemma lower {S : Finset V} (h : proper S) : G.edgeCutNumber ≤ cost G S := by
  rw [edgeCutNumber_eq G]; exact Nat.sInf_le ⟨S, h.1, h.2, rfl⟩

private lemma attained [Nontrivial V] : ∃ S : Finset V, proper S ∧ cost G S = G.edgeCutNumber := by
  rw [edgeCutNumber_eq G]; obtain ⟨x, y, ne⟩ := exists_pair_ne V
  have both : proper ({x} : Finset V) := ⟨singleton_nonempty _, ⟨y, by simp [ne.symm]⟩⟩
  obtain ⟨S, h₁, h₂, val⟩ := Nat.sInf_mem (s := {k | ∃ S : Finset V,
    S.Nonempty ∧ Sᶜ.Nonempty ∧ cost G S = k}) ⟨_, _, both.1, both.2, rfl⟩
  exact ⟨S, ⟨h₁, h₂⟩, val⟩

/-- **Cut certificate for an edge-connectivity bound.** In a finite graph on at least two
vertices, the edge connectivity is at least $k$ exactly when every nonempty proper vertex
set has at least $k$ crossing edges, counted once each.

Source: S. Špacapan, *A characterization of the edge connectivity of direct products of
graphs*, [§1, pp. 2–3](https://arxiv.org/pdf/1208.4995v1#page=2), for minimum cut size.
The formulation quantifying over vertex sets is proved here. -/
public theorem le_edgeCutNumber_iff [Nontrivial V] {k : ℕ} : k ≤ G.edgeCutNumber ↔
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (G.interedges S Sᶜ).card := by
  refine ⟨fun le S hs hc => le.trans (lower G ⟨hs, hc⟩), ?_⟩
  obtain ⟨S, hs, eq⟩ := attained G; exact fun h => (h S hs.1 hs.2).trans_eq eq

private lemma pos_cost (con : G.Preconnected) {S : Finset V} (h : proper S) : 1 ≤ cost G S := by
  obtain ⟨x, hx⟩ := h.1; obtain ⟨y, hy⟩ := h.2
  obtain ⟨a, ha, b, hb, adj⟩ :=
    con.exists_adj_of_mem_of_notMem (s := (S : Set V)) hx (mem_compl.mp hy)
  exact card_pos.mpr ⟨(a, b), G.mk_mem_interedges_iff.mpr ⟨ha, mem_compl.mpr hb, adj⟩⟩

-- Orienting edges out of S chooses exactly one representative of each unordered edge.
private lemma cut_inj (S : Finset V) :
    Set.InjOn (fun p : V × V => s(p.1, p.2)) (G.interedges S Sᶜ) := by
  intro p hp q hq eq; rcases Sym2.eq_iff.mp eq with h | h
  · exact Prod.ext h.1 h.2
  · exact False.elim ((mem_compl.mp (G.mem_interedges_iff.mp hq).2.1)
      (h.1 ▸ (G.mem_interedges_iff.mp hp).1))

/-- **Edge connectivity as a deletion threshold.** On a finite graph with at least two
vertices, deleting fewer than $k$ edges always preserves reachability between every pair
if and only if $k$ does not exceed the minimum cut size.

Source: S. Špacapan, *A characterization of the edge connectivity of direct products of
graphs*, [§1, pp. 2–3](https://arxiv.org/pdf/1208.4995v1#page=2), for the disconnecting-set
definition. The equivalence with the cut-side minimum, allowing initially disconnected
graphs, is proved here. -/
public theorem isEdgeConnected_iff_le_edgeCutNumber {α : Type*} [Finite α] [Nontrivial α]
    (G : SimpleGraph α) (k : ℕ) : G.IsEdgeConnected k ↔ k ≤ G.edgeCutNumber := by
  classical
  let _ := Fintype.ofFinite α
  constructor
  · intro safe; by_contra! lt
    obtain ⟨S, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, eq⟩ := attained G
    let E := (G.interedges S Sᶜ).image fun p => s(p.1, p.2)
    have size : E.card = cost G S := card_image_of_injOn (G.cut_inj S)
    have cuts {a b} (ha : a ∈ S) (hb : b ∉ S) (adj : G.Adj a b) : s(a, b) ∈ E :=
      mem_image_of_mem _ (G.mk_mem_interedges_iff.mpr ⟨ha, mem_compl.mpr hb, adj⟩)
    have short : (E : Set (Sym2 α)).encard < k := by simpa [size, eq] using lt
    obtain ⟨p⟩ := safe a b short
    obtain ⟨d, _, src, dst⟩ := p.exists_boundary_dart (S : Set α) ha (mem_compl.mp hb)
    exact (deleteEdges_adj.mp d.adj).2 (cuts src dst (deleteEdges_adj.mp d.adj).1)
  · intro le a b E short; by_contra fail
    let S := univ.filter (fun x => (G.deleteEdges E).Reachable a x)
    have mem (x) : x ∈ S ↔ (G.deleteEdges E).Reachable a x := by simp [S]
    have properS : proper S :=
      ⟨⟨a, (mem a).mpr .rfl⟩, ⟨b, mem_compl.mpr (fun h => fail ((mem b).mp h))⟩⟩
    let f (p : α × α) := s(p.1, p.2)
    have sub : (G.interedges S Sᶜ).image f ⊆ E.toFinset := by
      intro e he; obtain ⟨⟨u, v⟩, pair, rfl⟩ := mem_image.mp he
      obtain ⟨hu, hv, adj⟩ := G.mem_interedges_iff.mp pair
      apply Set.mem_toFinset.mpr; by_contra kept
      have reach := ((mem u).mp hu).trans (deleteEdges_adj.mpr ⟨adj, kept⟩).reachable
      exact mem_compl.mp hv ((mem v).mpr reach)
    have bound := card_le_card sub; rw [card_image_of_injOn (G.cut_inj S)] at bound
    have small : E.toFinset.card < k := by
      rw [Set.encard_eq_coe_toFinset_card] at short; exact_mod_cast short
    exact (small.not_ge (le.trans ((lower G properS).trans bound)))

/-- **Extended edge connectivity as a deletion threshold.** On a nontrivial finite graph,
$k$-edge-connectivity for $k\in\mathbb{N}\cup\{\infty\}$ is equivalent to $k$ being at most
the minimum cut size. In particular no such graph is infinitely edge-connected.

Source: S. Špacapan, *A characterization of the edge connectivity of direct products of
graphs*, [§1, pp. 2–3](https://arxiv.org/pdf/1208.4995v1#page=2), for the finite
disconnecting-set definition. The equivalence at an extended threshold is derived here. -/
public theorem isEdgeConnected_iff_le_edgeCutNumber_enat {α : Type*} [Finite α] [Nontrivial α]
    (G : SimpleGraph α) (k : ℕ∞) : G.IsEdgeConnected k ↔ k ≤ (G.edgeCutNumber : ℕ∞) := by
  induction k using ENat.recTopCoe with
  | top =>
    simp only [top_le_iff, ENat.natCast_ne_top, iff_false]
    intro ht
    have hh := (G.isEdgeConnected_iff_le_edgeCutNumber (G.edgeCutNumber + 1)).mp
      (fun u v ↦ (ht u v).anti le_top)
    omega
  | coe k => exact (G.isEdgeConnected_iff_le_edgeCutNumber k).trans (by simp)

private lemma cost_sum (S : Finset V) : cost G S = ∑ x, ∑ y,
    if x ∈ S ∧ y ∉ S ∧ G.Adj x y then 1 else 0 := by
  simp only [cost, interedges_def, card_filter, sum_product]
  simp only [← sum_filter]
  rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [hi])]
  apply sum_congr rfl; intro i hi; simp only [sum_const, smul_eq_mul, mul_one]
  congr 1; ext x; simp [hi]

private def row (S : Finset (V × W)) (x : V) : Finset W := univ.filter fun y => (x, y) ∈ S
private def col (S : Finset (V × W)) (y : W) : Finset V := univ.filter fun x => (x, y) ∈ S

public instance decidableBoxProdAdj : DecidableRel (G □ H).Adj := fun _ _ =>
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private lemma layers (S : Finset (V × W)) : cost (G □ H) S =
    (∑ x, cost H (row S x)) + ∑ y, cost G (col S y) := by
  classical
  simp only [cost_sum, Fintype.sum_prod_type, row, col, mem_filter, mem_univ, true_and]
  let h (x : V) (y v : W) := if (x, y) ∈ S ∧ (x, v) ∉ S ∧ H.Adj y v then 1 else 0
  let g (y : W) (x u : V) := if (x, y) ∈ S ∧ (u, y) ∉ S ∧ G.Adj x u then 1 else 0
  have split (x y u v) : (if (x, y) ∈ S ∧ (u, v) ∉ S ∧ (G □ H).Adj (x, y) (u, v) then 1 else 0) =
      (if u = x then h x y v else 0) + (if v = y then g y x u else 0) := by
    by_cases ex : u = x <;> by_cases ey : v = y <;> simp_all [h, g, boxProd_adj, eq_comm]
  simp_rw [split]; simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← ite_sum_zero]
  congr 1; rw [sum_comm]

-- At most |S|-1 neighbors of x are internal; all its remaining neighbors give cut edges.
private lemma single_lower {S : Finset V} {x : V} (hx : x ∈ S) :
    G.minDegree + 1 ≤ cost G S + S.card := by
  let N := G.neighborFinset x
  have part := card_filter_add_card_filter_not (s := N) (· ∈ S)
  have inner : N.filter (· ∈ S) ⊆ S.erase x := by
    intro y hy; obtain ⟨adj, mem⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset x y).mp adj).ne.symm, mem⟩
  have outer : (N.filter (· ∉ S)).card ≤ cost G S := by
    apply card_le_card_of_injOn (fun y => (x, y))
    · intro y hy; obtain ⟨adj, out⟩ := mem_filter.mp hy
      exact G.mk_mem_interedges_iff.mpr ⟨hx, mem_compl.mpr out, (G.mem_neighborFinset x y).mp adj⟩
    · exact (Prod.mk_right_injective x).injOn
  have hc := card_le_card inner; have he := card_erase_add_one hx
  change _ + _ = G.degree x at part
  have := G.minDegree_le_degree x; omega

-- One chosen fiber gives the degree bound. Every other occupied fiber contributes at
-- least one edge because it is proper and the factor is connected.
private lemma many_fibers {I : Type*} [Fintype I] (con : G.Preconnected)
    (F : I → Finset V) (C : Finset V) (cap : ∀ i, F i ⊆ C) (missing : ∀ i, (F i)ᶜ.Nonempty)
    {u : I} {v : V} (point : v ∈ F u) :
    G.minDegree + (univ.filter fun i => (F i).Nonempty).card ≤ (∑ i, cost G (F i)) + C.card := by
  classical
  let A := univ.filter fun i => (F i).Nonempty
  have hu : u ∈ A := mem_filter.mpr ⟨mem_univ _, ⟨v, point⟩⟩
  have per : (A.erase u).card ≤ ∑ i ∈ A.erase u, cost G (F i) := by
    simpa using sum_le_sum (s := A.erase u) (fun i hi => pos_cost G con
      ⟨(mem_filter.mp (mem_erase.mp hi).2).2, missing i⟩)
  have rest := sum_erase_add A (fun i => cost G (F i)) hu
  have card := card_erase_add_one hu
  have all := sum_le_univ_sum_of_nonneg (s := A) (fun i => Nat.zero_le (cost G (F i)))
  have one := single_lower G point; have c := card_le_card (cap u)
  change G.minDegree + A.card ≤ _; omega

private lemma rectangle (cg : G.Preconnected) (ch : H.Preconnected) (S : Finset (V × W))
    (point : S.Nonempty) {u : V} {v : W} (emptyR : ∀ j, (u, j) ∉ S) (emptyC : ∀ i, (i, v) ∉ S) :
    G.minDegree + H.minDegree ≤ cost (G □ H) S := by
  classical
  obtain ⟨⟨a, b⟩, ab⟩ := point
  let A := univ.filter fun i => (row S i).Nonempty
  let B := univ.filter fun j => (col S j).Nonempty
  have r := many_fibers H ch (row S) B (fun i j hj => mem_filter.mpr ⟨mem_univ _,
    ⟨i, by simpa [row, col] using hj⟩⟩) (fun i => ⟨v, by simp [row, emptyC]⟩)
    (show b ∈ row S a by simpa [row] using ab)
  have c := many_fibers G cg (col S) A (fun j i hi => mem_filter.mpr ⟨mem_univ _,
    ⟨j, by simpa [row, col] using hi⟩⟩) (fun j => ⟨u, by simp [col, emptyR]⟩)
    (show a ∈ col S b by simpa [col] using ab)
  change H.minDegree + A.card ≤ _ + B.card at r
  change G.minDegree + B.card ≤ _ + A.card at c
  rw [layers]; omega

private lemma const_of_not_proper {I : Type*} [Fintype I] [DecidableEq I] {A : Finset I}
    (bad : ¬proper A) (i j : I) : i ∈ A ↔ j ∈ A := by
  by_contra! diff; apply bad; rcases diff with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact ⟨⟨i, hi⟩, ⟨j, mem_compl.mpr hj⟩⟩
  · exact ⟨⟨j, hj⟩, ⟨i, mem_compl.mpr hi⟩⟩

private lemma all_cuts (cg : G.Connected) (ch : H.Connected) {S : Finset (V × W)}
    (hs : proper S) : min (G.edgeCutNumber * Fintype.card W)
      (min (H.edgeCutNumber * Fintype.card V) (G.minDegree + H.minDegree)) ≤ cost (G □ H) S := by
  classical
  by_cases rows : ∀ i, proper (row S i)
  · have le := sum_le_sum (s := univ) fun i _ => lower H (rows i)
    simp only [sum_const, card_univ, nsmul_eq_mul] at le
    rw [layers]; exact (min_le_right ..).trans ((min_le_left ..).trans
      ((Nat.mul_comm .. ▸ le).trans (Nat.le_add_right ..)))
  by_cases cols : ∀ j, proper (col S j)
  · have le := sum_le_sum (s := univ) fun j _ => lower G (cols j)
    simp only [sum_const, card_univ, nsmul_eq_mul] at le
    rw [layers]; exact (min_le_left ..).trans ((Nat.mul_comm .. ▸ le).trans (Nat.le_add_left ..))
  push Not at rows cols
  obtain ⟨u, hu⟩ := rows; obtain ⟨v, hv⟩ := cols
  -- The uncut row and column have the same color at their common vertex. Work on the
  -- opposite side of the cut, so both are empty there.
  have r (j) : (u, j) ∈ S ↔ (u, v) ∈ S := by simpa [row] using const_of_not_proper hu j v
  have c (i) : (i, v) ∈ S ↔ (u, v) ∈ S := by simpa [col] using const_of_not_proper hv i u
  apply (min_le_right ..).trans ((min_le_right ..).trans ?_)
  by_cases center : (u, v) ∈ S
  · have : Std.Symm (G □ H).Adj := (G □ H).symm
    have bound := rectangle G H cg.preconnected ch.preconnected Sᶜ hs.2
      (u := u) (v := v) (fun j => by simp [(r j).mpr center]) (fun i => by simp [(c i).mpr center])
    simpa only [cost, compl_compl, interedges,
      Rel.card_interedges_comm (r := (G □ H).Adj) Sᶜ S] using bound
  · exact rectangle G H cg.preconnected ch.preconnected S hs.1
      (fun j hj => center ((r j).mp hj)) (fun i hi => center ((c i).mp hi))

omit [DecidableEq W] [DecidableRel H.Adj] in
private lemma lift_column [Nonempty W] (S : Finset V) (hs : proper S) :
    (G □ H).edgeCutNumber ≤ cost G S * Fintype.card W := by
  classical
  let T := S ×ˢ (univ : Finset W)
  let w : W := Classical.arbitrary _
  have pp : proper T := by
    obtain ⟨x, hx⟩ := hs.1; obtain ⟨y, hy⟩ := hs.2
    exact ⟨⟨(x, w), by simp [T, hx]⟩, ⟨(y, w), by simpa [T] using hy⟩⟩
  have c (j : W) : col T j = S := by ext; simp [T, col]
  have r (i : V) : cost H (row T i) = 0 := by
    by_cases hi : i ∈ S <;> simp [cost_sum, row, T, hi]
  rw [Nat.mul_comm]
  simpa only [layers G H, r, c, sum_const_zero, zero_add, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id] using lower (G □ H) pp

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma lift_row [Nonempty V] (S : Finset W) (hs : proper S) :
    (G □ H).edgeCutNumber ≤ cost H S * Fintype.card V := by
  classical
  let T := (univ : Finset V) ×ˢ S
  let w : V := Classical.arbitrary _
  have pp : proper T := by
    obtain ⟨x, hx⟩ := hs.1; obtain ⟨y, hy⟩ := hs.2
    exact ⟨⟨(w, x), by simp [T, hx]⟩, ⟨(w, y), by simpa [T] using hy⟩⟩
  have r (i : V) : row T i = S := by ext; simp [T, row]
  have c (j : W) : cost G (col T j) = 0 := by
    by_cases hj : j ∈ S <;> simp [cost_sum, col, T, hj]
  rw [Nat.mul_comm]
  simpa only [layers G H, r, c, sum_const_zero, add_zero, sum_const, card_univ,
    nsmul_eq_mul, Nat.cast_id] using lower (G □ H) pp

omit [DecidableEq V] [DecidableEq W] in
private theorem connected_product [Nontrivial V] [Nontrivial W]
    (cg : G.Connected) (ch : H.Connected) : (G □ H).edgeCutNumber =
      min (G.edgeCutNumber * Fintype.card W)
        (min (H.edgeCutNumber * Fintype.card V) (G.minDegree + H.minDegree)) := by
  classical
  obtain ⟨S, hS, size⟩ := attained G
  obtain ⟨T, hT, count⟩ := attained H
  obtain ⟨u, du⟩ := G.exists_minimal_degree_vertex
  obtain ⟨v, dv⟩ := H.exists_minimal_degree_vertex
  have safe := ((G □ H).isEdgeConnected_iff_le_edgeCutNumber _).mpr le_rfl
  have deg := safe.le_degree (u := (u, v))
  rw [degree_boxProd, ← du, ← dv] at deg
  refine le_antisymm (le_min (size ▸ lift_column G H S hS)
    (le_min (count ▸ lift_row G H T hT) (by exact_mod_cast deg))) ?_
  obtain ⟨R, hR, eq⟩ := attained (G □ H)
  exact (all_cuts G H cg ch hR).trans_eq eq

private theorem cut_zero_of_not_connected {α : Type*} [Finite α] [Nontrivial α]
    (G : SimpleGraph α) (hc : ¬ G.Connected) : G.edgeCutNumber = 0 := by
  by_contra! hp
  apply hc
  have h1 := (G.isEdgeConnected_iff_le_edgeCutNumber 1).mpr (Nat.one_le_iff_ne_zero.mpr hp)
  exact h1.connected (by decide)

omit [DecidableEq V] [DecidableEq W] in
/-- **Edge connectivity of Cartesian products.** For finite simple graphs $G$ and $H$, each
with at least two vertices, the edge connectivity of their Cartesian product is
$\min\{|V(H)|\lambda(G), |V(G)|\lambda(H), \delta(G)+\delta(H)\}$. Here $\delta$ is minimum
degree and $\lambda$ is edge connectivity.

Source: Xu and Yang's edge-connectivity formula, as stated in Klavžar and Špacapan,
[*On the edge-connectivity of Cartesian product graphs*, §1, (2), p. 2](https://users.fmf.uni-lj.si/klavzar/preprints/EdgeConn-revised.pdf#page=2);
§2 gives a direct proof by cuts. -/
public theorem edgeCutNumber_boxProd [Nontrivial V] [Nontrivial W] : (G □ H).edgeCutNumber =
      min (G.edgeCutNumber * Fintype.card W)
        (min (H.edgeCutNumber * Fintype.card V) (G.minDegree + H.minDegree)) := by
  classical
  by_cases cg : G.Connected
  · by_cases ch : H.Connected
    · exact connected_product G H cg ch
    · rw [cut_zero_of_not_connected H ch, cut_zero_of_not_connected (G □ H)
        (fun conn ↦ ch conn.ofBoxProdRight)]; simp
  · rw [cut_zero_of_not_connected G cg, cut_zero_of_not_connected (G □ H)
      (fun conn ↦ cg conn.ofBoxProdLeft)]; simp

end SimpleGraph
