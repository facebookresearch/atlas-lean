/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Equalized edge colourings

Kempe changes and McDiarmid's equalized edge colourings, as used in Lemma 2.11 and Step 3 of
the proof of Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin.
Theory Ser. B 157 (2022), 429–450.

For a colouring $c$ of the unordered pairs of vertices and a colour $l$, `colorDegree H c l v` is
the number of edges of $H$ at $v$ with colour $l$, and `colorCount H c l` is the number of edges of
$H$ with colour $l$. If $c$ is proper and colour $i$ is used more often than colour $j$, swapping
$i$ and $j$ on a suitable component of the subgraph of edges coloured $i$ or $j$ moves exactly one
edge from colour $i$ to colour $j$. Repeating this gives a proper colouring with any prescribed
class sizes that sum to the number of edges and differ pairwise by at most one (C. McDiarmid,
*The solution of a timetabling problem*, J. Inst. Math. Appl. 9 (1972), 23–34
(not read; unverified)).

For a graph with no edge between a set $A$ and its complement and with equally many edges on both
sides, colouring the two sides separately with the same class sizes gives a colouring in which
every colour class has as many edges inside $A$ as outside $A$.

## Main definitions

* `colorDegree`, `colorCount`: colour degrees and colour class sizes.
* `eqSize`: the class sizes $\lfloor e/k \rfloor + [l < e \bmod k]$ of an equalized colouring.
* `sideGraph`: the edges of a graph with both ends in a set.

## Main results

* `sum_colorDegree`: $\sum_v d_l(v) = 2 e_l$.
* `exists_kempe_step`: a Kempe change moving one edge from a larger to a smaller colour class.
* `exists_isProperSym2Coloring_colorCount_eq`: proper colourings with prescribed class sizes.
* `exists_balanced_isProperSym2Coloring`: balanced colourings of graphs with two equal sides.

The Kempe-change and component-counting arguments adapt the private ones of
`MathlibExt/Combinatorics/SimpleGraph/Vizing.lean`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted
  (IsProperSym2Coloring IsProperEdgeColoring vizing)

variable {V : Type*}

section Counts

variable [Fintype V] {K : Type*} [DecidableEq K] (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
  (c : Sym2 V → K)

-- **Colour degree.** Let $H$ be a simple graph on a finite vertex set $V$ and let $c$ assign a
-- colour in $K$ to every unordered pair of vertices. For a colour $l \in K$ and a vertex $v$, the
-- colour-$l$ degree $d_l(v)$ is the number of neighbours $w$ of $v$ in $H$ with
-- $c(\{v, w\}) = l$.
def colorDegree (l : K) (v : V) : ℕ :=
  (univ.filter fun w => H.Adj v w ∧ c s(v, w) = l).card

-- **Colour class size.** Let $H$ be a simple graph on a finite vertex set $V$ and let $c$
-- assign a colour in $K$ to every unordered pair of vertices. For a colour $l \in K$, the number
-- $e_l$ of edges of colour $l$ is the number of edges $e$ of $H$ with $c(e) = l$.
def colorCount (l : K) : ℕ :=
  (H.edgeFinset.filter fun e => c e = l).card

-- **Handshake lemma for one colour.** Let $H$ be a simple graph on a finite vertex set $V$,
-- let $c$ assign a colour in $K$ to every unordered pair of vertices, and let $l \in K$. Write
-- $d_l(v)$ for the number of neighbours $w$ of $v$ in $H$ with $c(\{v, w\}) = l$, and $e_l$ for the
-- number of edges of $H$ of colour $l$. Then $\sum_{v \in V} d_l(v) = 2 e_l$. The colouring need
-- not be proper.
theorem sum_colorDegree (l : K) : ∑ v, colorDegree H c l v = 2 * colorCount H c l := by
  classical
  let Hl : _root_.SimpleGraph V :=
    { Adj := fun u w => H.Adj u w ∧ c s(u, w) = l
      symm := ⟨fun u w h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
  have h1 : ∀ v, Hl.degree v = colorDegree H c l v := by
    intro v
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    unfold colorDegree
    congr 1
    ext w
    rw [_root_.SimpleGraph.mem_neighborFinset, mem_filter]
    exact ⟨fun h => ⟨mem_univ w, h⟩, fun h => h.2⟩
  have h2 : Hl.edgeFinset.card = colorCount H c l := by
    unfold colorCount
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u w =>
      rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet, mem_filter,
        _root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet]
  rw [← h2, ← Hl.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl (fun v _ => (h1 v).symm)

-- In a proper colouring every colour degree is at most one.
private theorem colorDegree_le_one (hc : IsProperSym2Coloring H c) (l : K) (v : V) :
    colorDegree H c l v ≤ 1 := by
  unfold colorDegree
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [mem_filter] at ha hb
  by_contra hne
  exact hc ha.2.1 hb.2.1 hne (ha.2.2.trans hb.2.2.symm)

-- **Colour classes partition the edges.** $\sum_l e_l = |E(H)|$.
private theorem sum_colorCount [Fintype K] : ∑ l, colorCount H c l = H.edgeFinset.card :=
  (Finset.card_eq_sum_card_fiberwise (fun e _ => mem_univ (c e))).symm

-- **Colour degrees add up to the degree.** $\sum_l d_l(v) = d_H(v)$.
theorem sum_colorDegree_eq_degree [Fintype K] (v : V) :
    ∑ l, colorDegree H c l v = H.degree v := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_sum_card_fiberwise (f := fun w => c s(v, w)) (t := univ)
      (fun w _ => mem_univ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold colorDegree
  congr 1
  ext w
  rw [mem_filter, mem_filter, _root_.SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ w, h⟩⟩

end Counts

section KempeGraph

variable {K : Type*} {H : _root_.SimpleGraph V} {c : Sym2 V → K}

-- **Kempe graph.** The subgraph of $H$ formed by the edges of colour $i$ or $j$.
def kempeGraph (H : _root_.SimpleGraph V) (c : Sym2 V → K) (i j : K) : _root_.SimpleGraph V where
  Adj u w := H.Adj u w ∧ (c s(u, w) = i ∨ c s(u, w) = j)
  symm := ⟨fun u w h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩

-- Adjacency in the Kempe graph.
theorem kempeGraph_adj {i j : K} {u w : V} :
    (kempeGraph H c i j).Adj u w ↔ H.Adj u w ∧ (c s(u, w) = i ∨ c s(u, w) = j) :=
  Iff.rfl

end KempeGraph

section Kempe

variable {K : Type*} [DecidableEq K] {H : _root_.SimpleGraph V} {c : Sym2 V → K}

instance (H : _root_.SimpleGraph V) [DecidableRel H.Adj] (c : Sym2 V → K) (i j : K) :
    DecidableRel (kempeGraph H c i j).Adj :=
  fun u w => inferInstanceAs (Decidable (H.Adj u w ∧ (c s(u, w) = i ∨ c s(u, w) = j)))

-- **Kempe swap.** Swap the colours $i$ and $j$ on the pairs with both ends in $S$.
noncomputable def kempeSwap (c : Sym2 V → K) (i j : K) (S : Set V) : Sym2 V → K :=
  open Classical in
  fun e => if ∀ x ∈ e, x ∈ S then Equiv.swap i j (c e) else c e

private theorem kempeSwap_apply_of_mem {i j : K} {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → H.Adj x y → (c s(x, y) = i ∨ c s(x, y) = j) → y ∈ S)
    {x y : V} (h : H.Adj x y) (hx : x ∈ S) :
    kempeSwap c i j S s(x, y) = Equiv.swap i j (c s(x, y)) := by
  by_cases hall : ∀ z ∈ s(x, y), z ∈ S
  · simp only [kempeSwap]
    rw [ite_eq_left hall]
  · have hy : y ∉ S := by
      intro hyS
      exact hall (fun a ha => by rw [Sym2.mem_iff] at ha; rcases ha with rfl | rfl <;> assumption)
    have hne1 : c s(x, y) ≠ i := fun heq => hy (hclosed hx h (Or.inl heq))
    have hne2 : c s(x, y) ≠ j := fun heq => hy (hclosed hx h (Or.inr heq))
    simp only [kempeSwap]
    rw [ite_eq_right hall]
    exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm

private theorem kempeSwap_apply_of_notMem {i j : K} {S : Set V} {x y : V} (hx : x ∉ S) :
    kempeSwap c i j S s(x, y) = c s(x, y) := by
  have hall : ¬ ∀ z ∈ s(x, y), z ∈ S := fun h => hx (h x (Sym2.mem_mk_left x y))
  simp only [kempeSwap]
  rw [ite_eq_right hall]

private theorem isProperSym2Coloring_kempeSwap (hc : IsProperSym2Coloring H c) {i j : K}
    {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → H.Adj x y → (c s(x, y) = i ∨ c s(x, y) = j) → y ∈ S) :
    IsProperSym2Coloring H (kempeSwap c i j S) := by
  intro x y z hxy hxz hne
  by_cases hx : x ∈ S
  · rw [kempeSwap_apply_of_mem hclosed hxy hx, kempeSwap_apply_of_mem hclosed hxz hx]
    exact (Equiv.swap i j).injective.ne (hc hxy hxz hne)
  · rw [kempeSwap_apply_of_notMem hx, kempeSwap_apply_of_notMem hx]
    exact hc hxy hxz hne

private theorem colorDegree_kempeSwap_of_mem [Fintype V] [DecidableRel H.Adj] {i j : K} {S : Set V}
    (hclosed : ∀ {x y : V}, x ∈ S → H.Adj x y → (c s(x, y) = i ∨ c s(x, y) = j) → y ∈ S)
    {x : V} (hx : x ∈ S) (l : K) :
    colorDegree H (kempeSwap c i j S) l x = colorDegree H c (Equiv.swap i j l) x := by
  unfold colorDegree
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨h, ?_⟩
    rw [kempeSwap_apply_of_mem hclosed h hx] at hw
    rw [← hw, Equiv.swap_apply_self]
  · rintro ⟨h, hw⟩
    refine ⟨h, ?_⟩
    rw [kempeSwap_apply_of_mem hclosed h hx, hw, Equiv.swap_apply_self]

private theorem colorDegree_kempeSwap_of_notMem [Fintype V] [DecidableRel H.Adj] {i j : K}
    {S : Set V} {x : V} (hx : x ∉ S)
    (l : K) : colorDegree H (kempeSwap c i j S) l x = colorDegree H c l x := by
  unfold colorDegree
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rw [kempeSwap_apply_of_notMem hx]

private theorem kempeGraph_degree_le [Fintype V] [DecidableRel H.Adj] {i j : K} (v : V) :
    (kempeGraph H c i j).degree v ≤ colorDegree H c i v + colorDegree H c j v := by
  classical
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro w hw
  rw [_root_.SimpleGraph.mem_neighborFinset, kempeGraph_adj] at hw
  rcases hw.2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hw.1, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hw.1, h⟩)

/-- A connected graph of maximum degree at most two has at most two vertices of degree at most
one. -/
private theorem card_filter_degree_le_one_le_two_of_connected
    {W : Type*} [Fintype W]
    {Γ : _root_.SimpleGraph W} [DecidableRel Γ.Adj]
    (hconn : Γ.Connected) (hdeg : ∀ x, Γ.degree x ≤ 2) :
    (Finset.univ.filter (fun x => Γ.degree x ≤ 1)).card ≤ 2 := by
  classical
  have hconn' : Fintype.card W ≤ Γ.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at h
    have hedge : Nat.card (↑Γ.edgeSet) = Γ.edgeFinset.card := by
      rw [_root_.SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    omega
  have hhand : ∑ x : W, Γ.degree x = 2 * Γ.edgeFinset.card :=
    _root_.SimpleGraph.sum_degrees_eq_twice_card_edges Γ
  have hpt : ∀ x : W, Γ.degree x + (if Γ.degree x ≤ 1 then 1 else 0) ≤ 2 := by
    intro x
    by_cases hx : Γ.degree x ≤ 1
    · rw [ite_eq_left hx]
      omega
    · rw [ite_eq_right hx]
      exact hdeg x
  have hsum : ∑ x : W, (Γ.degree x + (if Γ.degree x ≤ 1 then 1 else 0)) ≤ ∑ _x : W, 2 :=
    Finset.sum_le_sum (fun x _ => hpt x)
  rw [Finset.sum_add_distrib, hhand] at hsum
  have hboole : (∑ x : W, (if Γ.degree x ≤ 1 then 1 else 0)) =
      (Finset.univ.filter (fun x => Γ.degree x ≤ 1)).card := by
    simp
  have hconst : (∑ _x : W, 2) = 2 * Fintype.card W := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hboole, hconst] at hsum
  omega

/-- In a graph of maximum degree two, a set of pairwise reachable vertices of degree at most one
has at most two elements. -/
private theorem card_le_two_of_forall_reachable_of_degree_le_one [Fintype V]
    {Γ : _root_.SimpleGraph V} [DecidableRel Γ.Adj]
    (hdeg : ∀ x, Γ.degree x ≤ 2)
    {A : Finset V} (hA1 : ∀ a ∈ A, Γ.degree a ≤ 1)
    (hAreach : ∀ a ∈ A, ∀ b ∈ A, Γ.Reachable a b) :
    A.card ≤ 2 := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨a0, ha0⟩ := hA
    set C : Γ.ConnectedComponent := Γ.connectedComponentMk a0 with hC
    have hconn : (Γ.induce C.supp).Connected :=
      _root_.SimpleGraph.ConnectedComponent.connected_toSimpleGraph C
    have hdegC : ∀ x : ↥(C.supp), (Γ.induce C.supp).degree x ≤ 2 := by
      intro x
      have hsub : Γ.neighborSet x.val ⊆ C.supp := by
        intro w hw
        rw [_root_.SimpleGraph.mem_neighborSet] at hw
        exact _root_.SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C x.property hw
      have heq := _root_.SimpleGraph.degree_induce_of_neighborSet_subset (G := Γ) hsub
      rw [heq]
      exact hdeg x.val
    have hlow := card_filter_degree_le_one_le_two_of_connected hconn hdegC
    have hAsupp : ∀ a ∈ A, a ∈ C.supp := by
      intro a haA
      rw [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff, hC]
      exact (_root_.SimpleGraph.ConnectedComponent.sound (hAreach a0 ha0 a haA)).symm
    let T := Finset.univ.filter (fun x : ↥(C.supp) => (Γ.induce C.supp).degree x ≤ 1)
    let e : ↥(C.supp) ↪ V := Function.Embedding.subtype _
    have hsub : A ⊆ T.map e := by
      intro a haA
      have hmem : (⟨a, hAsupp a haA⟩ : ↥(C.supp)) ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub2 : Γ.neighborSet a ⊆ C.supp := by
          intro w hw
          rw [_root_.SimpleGraph.mem_neighborSet] at hw
          exact _root_.SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C
            (hAsupp a haA) hw
        have heq := _root_.SimpleGraph.degree_induce_of_neighborSet_subset (G := Γ)
          (v := (⟨a, hAsupp a haA⟩ : ↥(C.supp))) hsub2
        rw [heq]
        exact hA1 a haA
      exact Finset.mem_map.mpr ⟨⟨a, hAsupp a haA⟩, hmem, rfl⟩
    calc A.card ≤ (T.map e).card := Finset.card_le_card hsub
      _ = T.card := Finset.card_map e
      _ ≤ 2 := hlow
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
    exact Nat.zero_le 2

-- **A Kempe change.** Let $H$ be a simple graph on a finite vertex set and let $c$ assign a
-- colour in $K$ to every unordered pair of vertices so that $c$ is a proper colouring of $H$:
-- $c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both neighbours of $x$ in $H$. For a colour
-- $l$ let $e_l$ be the number of edges of $H$ of colour $l$ under $c$. If $e_j < e_i$ for colours
-- $i, j \in K$, then there is a proper colouring $c'$ of $H$ by $K$, in the same sense, such that
-- the numbers $e'_l$ of edges of colour $l$ under $c'$ satisfy $e'_i + 1 = e_i$, $e'_j = e_j + 1$
-- and $e'_l = e_l$ for every colour $l$ other than $i$ and $j$.
--
-- The proof swaps $i$ and $j$ on a component of the subgraph of edges coloured $i$ or $j$.
theorem exists_kempe_step [Fintype V] [DecidableRel H.Adj] (hc : IsProperSym2Coloring H c)
    {i j : K} (hlt : colorCount H c j < colorCount H c i) :
    ∃ c' : Sym2 V → K, IsProperSym2Coloring H c' ∧ colorCount H c' i + 1 = colorCount H c i ∧
      colorCount H c' j = colorCount H c j + 1 ∧
      ∀ l, l ≠ i → l ≠ j → colorCount H c' l = colorCount H c l := by
  classical
  let D : V → ℤ := fun v => (colorDegree H c i v : ℤ) - colorDegree H c j v
  have hDsum : ∑ v, D v = 2 * (colorCount H c i : ℤ) - 2 * colorCount H c j := by
    simp only [D, Finset.sum_sub_distrib]
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_colorDegree, sum_colorDegree]
    push_cast
    ring
  -- a component on which colour `i` has more edges than colour `j`
  obtain ⟨C, hC⟩ : ∃ C : (kempeGraph H c i j).ConnectedComponent,
      0 < ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C), D v := by
    by_contra hcon
    push Not at hcon
    have hmaps : ∀ v ∈ (univ : Finset V), (kempeGraph H c i j).connectedComponentMk v ∈
        univ.image (kempeGraph H c i j).connectedComponentMk :=
      fun v _ => mem_image_of_mem _ (mem_univ v)
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps D
    have hle : ∑ C ∈ univ.image (kempeGraph H c i j).connectedComponentMk,
        ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C), D v ≤ 0 :=
      Finset.sum_nonpos (fun C _ => hcon C)
    rw [hfib, hDsum] at hle
    omega
  have hclosed : ∀ {x y : V}, x ∈ C.supp → H.Adj x y → (c s(x, y) = i ∨ c s(x, y) = j) →
      y ∈ C.supp :=
    fun hx hadj hcol => C.mem_supp_of_adj_mem_supp hx (kempeGraph_adj.mpr ⟨hadj, hcol⟩)
  have hmemSf : ∀ v,
      v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C) ↔
        v ∈ C.supp := by
    intro v
    rw [mem_filter, _root_.SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩
  refine ⟨kempeSwap c i j C.supp, isProperSym2Coloring_kempeSwap hc hclosed, ?_⟩
  -- colour degrees after the swap
  have hsum' : ∀ l, 2 * colorCount H (kempeSwap c i j C.supp) l =
      ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
          colorDegree H c (Equiv.swap i j l) v +
        ∑ v ∈ univ.filter (fun v => ¬ (kempeGraph H c i j).connectedComponentMk v = C),
          colorDegree H c l v := by
    intro l
    rw [← sum_colorDegree, ← Finset.sum_filter_add_sum_filter_not univ
      (fun v => (kempeGraph H c i j).connectedComponentMk v = C)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      exact colorDegree_kempeSwap_of_mem hclosed ((hmemSf v).mp hv) l
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v ∉ C.supp := by
        rw [← hmemSf, mem_filter]
        rw [mem_filter] at hv
        exact fun h => hv.2 h.2
      exact colorDegree_kempeSwap_of_notMem hv' l
  have hsum : ∀ l, 2 * colorCount H c l =
      ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
          colorDegree H c l v +
        ∑ v ∈ univ.filter (fun v => ¬ (kempeGraph H c i j).connectedComponentMk v = C),
          colorDegree H c l v := by
    intro l
    rw [← sum_colorDegree, Finset.sum_filter_add_sum_filter_not]
  -- the component sum of `D` is at most two
  have hDle : ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
      D v ≤ 2 := by
    have hpt : ∀ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
        D v ≤ if (kempeGraph H c i j).degree v ≤ 1 then 1 else 0 := by
      intro v _
      have hi1 := colorDegree_le_one H c hc i v
      have hj1 := colorDegree_le_one H c hc j v
      have hk := kempeGraph_degree_le (H := H) (c := c) (i := i) (j := j) v
      simp only [D]
      split_ifs with h
      · omega
      · omega
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_boole]
    have hcard : ((univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C)).filter
        fun v => (kempeGraph H c i j).degree v ≤ 1).card ≤ 2 := by
      refine card_le_two_of_forall_reachable_of_degree_le_one (Γ := kempeGraph H c i j) ?_ ?_ ?_
      · intro x
        have hi1 := colorDegree_le_one H c hc i x
        have hj1 := colorDegree_le_one H c hc j x
        have hk := kempeGraph_degree_le (H := H) (c := c) (i := i) (j := j) x
        omega
      · intro a ha
        exact (mem_filter.mp ha).2
      · intro a ha b hb
        have ha' := (mem_filter.mp (mem_filter.mp ha).1).2
        have hb' := (mem_filter.mp (mem_filter.mp hb).1).2
        exact _root_.SimpleGraph.ConnectedComponent.exact (ha'.trans hb'.symm)
    exact_mod_cast hcard
  have hi' := hsum' i
  have hj' := hsum' j
  have hi := hsum i
  have hj := hsum j
  rw [Equiv.swap_apply_left] at hi'
  rw [Equiv.swap_apply_right] at hj'
  have hDS : ∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C), D v =
      ((∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
        colorDegree H c i v : ℕ) : ℤ) -
      ((∑ v ∈ univ.filter (fun v => (kempeGraph H c i j).connectedComponentMk v = C),
        colorDegree H c j v : ℕ) : ℤ) := by
    simp only [D, Finset.sum_sub_distrib]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro l hli hlj
    have hl' := hsum' l
    have hl := hsum l
    rw [Equiv.swap_apply_of_ne_of_ne hli hlj] at hl'
    omega

-- **Equalized class sizes.** $\lfloor e / k \rfloor + 1$ for the first $e \bmod k$ colours and
-- $\lfloor e / k \rfloor$ for the others.
def eqSize (e k : ℕ) (l : Fin k) : ℕ :=
  e / k + if (l : ℕ) < e % k then 1 else 0

-- The equalized class sizes add up to $e$ when $k > 0$.
private theorem sum_eqSize (e : ℕ) {k : ℕ} (hk : 0 < k) : ∑ l : Fin k, eqSize e k l = e := by
  unfold eqSize
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_boole, Fin.card_filter_val_lt, Nat.cast_id,
    min_eq_right (Nat.mod_lt e hk).le]
  exact Nat.div_add_mod e k

-- Equalized class sizes are at least $\lfloor e/k \rfloor$.
private theorem div_le_eqSize (e k : ℕ) (l : Fin k) : e / k ≤ eqSize e k l :=
  Nat.le_add_right _ _

-- Equalized class sizes are at most $\lfloor e/k \rfloor + 1$.
private theorem eqSize_le_div_add_one (e k : ℕ) (l : Fin k) : eqSize e k l ≤ e / k + 1 := by
  unfold eqSize
  split_ifs <;> omega

-- Equalized class sizes differ by at most one.
theorem eqSize_le_eqSize_add_one (e k : ℕ) (l m : Fin k) : eqSize e k l ≤ eqSize e k m + 1 := by
  unfold eqSize
  split_ifs <;> omega

/-- **Prescribed class sizes (McDiarmid).** Let $H$ be a simple graph on a finite vertex set with
edge set $E(H)$, let $K$ be a finite set of colours, and let $c$ assign a colour in $K$ to every
unordered pair of vertices so that $c$ is a proper colouring of $H$:
$c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both neighbours of $x$ in $H$. Let
$s : K \to \mathbb N$ satisfy $\sum_{l \in K} s(l) = |E(H)|$ and $s(l) \le s(m) + 1$ for all
$l, m \in K$. Then $H$ has a proper colouring $c'$ by $K$, in the same sense, with exactly $s(l)$
edges $e$ of $H$ satisfying $c'(e) = l$, for every $l \in K$.

Source: [C. McDiarmid, *The solution of a timetabling problem*][mcdiarmid1972timetabling]
(not read; unverified).
-/
theorem exists_isProperSym2Coloring_colorCount_eq [Fintype V] [DecidableRel H.Adj] [Fintype K]
    (hc : IsProperSym2Coloring H c)
    (s : K → ℕ) (hs : ∑ l, s l = H.edgeFinset.card) (hs1 : ∀ l m, s l ≤ s m + 1) :
    ∃ c' : Sym2 V → K, IsProperSym2Coloring H c' ∧ ∀ l, colorCount H c' l = s l := by
  let pot : (Sym2 V → K) → ℕ := fun c =>
    ∑ l, ((colorCount H c l - s l) + (s l - colorCount H c l))
  have key : ∀ n, ∀ c : Sym2 V → K, IsProperSym2Coloring H c → pot c = n →
      ∃ c' : Sym2 V → K, IsProperSym2Coloring H c' ∧ ∀ l, colorCount H c' l = s l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hn
      by_cases hall : ∀ l, colorCount H c l = s l
      · exact ⟨c, hc, hall⟩
      have hsum : ∑ l, colorCount H c l = ∑ l, s l := by rw [sum_colorCount, hs]
      obtain ⟨i, hi⟩ : ∃ i, s i < colorCount H c i := by
        by_contra h
        push Not at h
        apply hall
        intro l
        exact (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp hsum l (mem_univ l)
      obtain ⟨j, hj⟩ : ∃ j, colorCount H c j < s j := by
        by_contra h
        push Not at h
        have := Finset.sum_lt_sum (fun l _ => h l) ⟨i, mem_univ i, hi⟩
        omega
      have hlt : colorCount H c j < colorCount H c i := by
        have := hs1 j i
        omega
      obtain ⟨c', hc', h1, h2, h3⟩ := exists_kempe_step hc hlt
      refine ih (pot c') ?_ c' hc' rfl
      rw [← hn]
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ i, ?_⟩
      · by_cases hli : l = i
        · subst hli
          omega
        · by_cases hlj : l = j
          · subst hlj
            omega
          · rw [h3 l hli hlj]
      · omega
  exact key _ c hc rfl

end Kempe

section Vizing

variable [Fintype V]

/-- **Proper colourings of pairs from Vizing's theorem.** A graph $H$ with maximum degree less
than $k$ has a proper colouring of its pairs of vertices with colours in $\{0, \dots, k-1\}$.
This restates Vizing's theorem,
`MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.vizing`, for colourings of pairs. -/
private theorem exists_isProperSym2Coloring_of_maxDegree_lt (H : _root_.SimpleGraph V)
    [DecidableRel H.Adj] {k : ℕ} (hk : H.maxDegree < k) :
    ∃ c : Sym2 V → Fin k, IsProperSym2Coloring H c := by
  obtain ⟨C, hC⟩ := vizing H
  refine ⟨fun z => if hz : z ∈ H.edgeSet then Fin.castLE hk (C ⟨z, hz⟩) else ⟨0, by omega⟩, ?_⟩
  intro x y z hxy hxz hyz heq
  dsimp only at heq
  rw [dite_eq_left (H.mem_edgeSet.mpr hxy), dite_eq_left (H.mem_edgeSet.mpr hxz)] at heq
  exact hC hxy hxz hyz (Fin.ext (by simpa using congrArg Fin.val heq))

end Vizing

section Sides

variable [Fintype V] [DecidableEq V]

-- **The edges inside a set.** `sideGraph I A` has the edges of $I$ with both ends in $A$.
def sideGraph (I : _root_.SimpleGraph V) (A : Finset V) : _root_.SimpleGraph V where
  Adj u w := I.Adj u w ∧ u ∈ A ∧ w ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun u h => I.loopless.irrefl u h.1⟩

instance (I : _root_.SimpleGraph V) [DecidableRel I.Adj] (A : Finset V) :
    DecidableRel (sideGraph I A).Adj :=
  fun u w => inferInstanceAs (Decidable (I.Adj u w ∧ u ∈ A ∧ w ∈ A))

variable {I : _root_.SimpleGraph V} [DecidableRel I.Adj] {A : Finset V}

private theorem sideGraph_degree_of_mem (hside : ∀ u w, I.Adj u w → (u ∈ A ↔ w ∈ A)) {v : V}
    (hv : v ∈ A) : (sideGraph I A).degree v = I.degree v := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
    ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [_root_.SimpleGraph.mem_neighborFinset, _root_.SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, hv, (hside v w h).mp hv⟩⟩

private theorem sideGraph_degree_of_notMem {v : V} (hv : v ∉ A) :
    (sideGraph I A).degree v = 0 := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext w
  rw [_root_.SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => absurd h.2.1 hv, fun h => absurd h (Finset.notMem_empty w)⟩

private theorem sum_sideGraph_degree (hside : ∀ u w, I.Adj u w → (u ∈ A ↔ w ∈ A)) :
    ∑ v, (sideGraph I A).degree v = ∑ v ∈ A, I.degree v := by
  rw [← Finset.sum_subset (subset_univ A) (fun v _ hv => sideGraph_degree_of_notMem hv)]
  exact Finset.sum_congr rfl fun v hv => sideGraph_degree_of_mem hside hv

private theorem sideGraph_maxDegree_le (k : ℕ) (hk : I.maxDegree < k) :
    (sideGraph I A).maxDegree < k := by
  have : (sideGraph I A).maxDegree ≤ I.maxDegree := by
    refine _root_.SimpleGraph.maxDegree_le_of_forall_degree_le (G := sideGraph I A) _ fun v => ?_
    refine le_trans ?_ (I.degree_le_maxDegree v)
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
      ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    refine card_le_card fun w hw => ?_
    rw [_root_.SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.1
  omega

private theorem sum_colorDegree_sideGraph (hside : ∀ u w, I.Adj u w → (u ∈ A ↔ w ∈ A))
    {K : Type*} [DecidableEq K] (c c₀ : Sym2 V → K)
    (hcc : ∀ v w, v ∈ A → w ∈ A → c s(v, w) = c₀ s(v, w)) (l : K) :
    ∑ v ∈ A, colorDegree I c l v = 2 * colorCount (sideGraph I A) c₀ l := by
  rw [← sum_colorDegree]
  rw [← Finset.sum_subset (subset_univ A) (fun v _ hv => ?_)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    unfold colorDegree
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, hl⟩
      have hw := (hside v w h).mp hv
      exact ⟨⟨h, hv, hw⟩, (hcc v w hv hw).symm.trans hl⟩
    · rintro ⟨h, hl⟩
      exact ⟨h.1, (hcc v w hv h.2.2).trans hl⟩
  · unfold colorDegree
    rw [Finset.card_eq_zero]
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => absurd h.1.2.1 hv, fun h => absurd h (Finset.notMem_empty w)⟩

/-- **Balanced colourings of graphs with two equal sides.** Let $I$ be a simple graph on a finite
vertex set $V$ and let $A \subseteq V$ be such that every edge of $I$ has both ends in $A$ or
both ends in $V \setminus A$. Suppose that
$D = \sum_{v \in A} d_I(v)$ equals $\sum_{v \in V \setminus A} d_I(v)$, and let $k$ be a natural
number larger than the maximum degree of $I$. Then there is a map $c$ from the unordered pairs of
vertices to $\{0, \dots, k-1\}$ that is a proper colouring of $I$
($c(\{x, y\}) \ne c(\{x, z\})$ whenever $y \ne z$ are both neighbours of $x$ in $I$) with the
following property for every colour $l$. Writing $d_l(v)$ for the number of neighbours $w$ of $v$
in $I$ with $c(\{v, w\}) = l$ and $\sigma_l = \sum_{v \in A} d_l(v)$, we have
$\sigma_l = \sum_{v \in V \setminus A} d_l(v)$ and
$2 \lfloor \lfloor D / 2 \rfloor / k \rfloor \le \sigma_l \le
2 (\lfloor \lfloor D / 2 \rfloor / k \rfloor + 1)$.

This is derived here: each side is coloured separately with the same equalized class sizes
(`exists_isProperSym2Coloring_colorCount_eq`). -/
theorem exists_balanced_isProperSym2Coloring (hside : ∀ u w, I.Adj u w → (u ∈ A ↔ w ∈ A))
    {k : ℕ} (hk : I.maxDegree < k)
    (hedge : ∑ v ∈ A, I.degree v = ∑ v ∈ Aᶜ, I.degree v) :
    ∃ c : Sym2 V → Fin k, IsProperSym2Coloring I c ∧ ∀ l,
      ∑ v ∈ A, colorDegree I c l v = ∑ v ∈ Aᶜ, colorDegree I c l v ∧
      2 * ((∑ v ∈ A, I.degree v) / 2 / k) ≤ ∑ v ∈ A, colorDegree I c l v ∧
      ∑ v ∈ A, colorDegree I c l v ≤ 2 * ((∑ v ∈ A, I.degree v) / 2 / k + 1) := by
  classical
  have hk0 : 0 < k := by omega
  have hsideC : ∀ u w, I.Adj u w → (u ∈ Aᶜ ↔ w ∈ Aᶜ) := by
    intro u w h
    rw [mem_compl, mem_compl, not_iff_not]
    exact hside u w h
  set e := (∑ v ∈ A, I.degree v) / 2 with he
  have hEA : (sideGraph I A).edgeFinset.card = e := by
    have := (sideGraph I A).sum_degrees_eq_twice_card_edges
    rw [sum_sideGraph_degree hside] at this
    omega
  have hEB : (sideGraph I Aᶜ).edgeFinset.card = e := by
    have := (sideGraph I Aᶜ).sum_degrees_eq_twice_card_edges
    rw [sum_sideGraph_degree hsideC, ← hedge] at this
    omega
  obtain ⟨cA0, hcA0⟩ := exists_isProperSym2Coloring_of_maxDegree_lt (sideGraph I A)
    (sideGraph_maxDegree_le k hk)
  obtain ⟨cB0, hcB0⟩ := exists_isProperSym2Coloring_of_maxDegree_lt (sideGraph I Aᶜ)
    (sideGraph_maxDegree_le k hk)
  obtain ⟨cA, hcA, hcAs⟩ := exists_isProperSym2Coloring_colorCount_eq hcA0 (eqSize e k)
    (by rw [sum_eqSize e hk0, hEA]) (eqSize_le_eqSize_add_one e k)
  obtain ⟨cB, hcB, hcBs⟩ := exists_isProperSym2Coloring_colorCount_eq hcB0 (eqSize e k)
    (by rw [sum_eqSize e hk0, hEB]) (eqSize_le_eqSize_add_one e k)
  let c : Sym2 V → Fin k := fun z => if ∀ x ∈ z, x ∈ A then cA z else cB z
  have hcAeq : ∀ v w, v ∈ A → w ∈ A → c s(v, w) = cA s(v, w) := by
    intro v w hv hw
    have hall : ∀ x ∈ s(v, w), x ∈ A := by
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    simp only [c]
    rw [ite_eq_left hall]
  have hcBeq : ∀ v w, v ∈ Aᶜ → w ∈ Aᶜ → c s(v, w) = cB s(v, w) := by
    intro v w hv _
    have hall : ¬ ∀ x ∈ s(v, w), x ∈ A := fun h => (mem_compl.mp hv) (h v (Sym2.mem_mk_left v w))
    simp only [c]
    rw [ite_eq_right hall]
  refine ⟨c, ?_, fun l => ?_⟩
  · intro x y z hxy hxz hyz
    by_cases hx : x ∈ A
    · have hy := (hside x y hxy).mp hx
      have hz := (hside x z hxz).mp hx
      rw [hcAeq x y hx hy, hcAeq x z hx hz]
      exact hcA ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz
    · have hx' : x ∈ Aᶜ := mem_compl.mpr hx
      have hy := (hsideC x y hxy).mp hx'
      have hz := (hsideC x z hxz).mp hx'
      rw [hcBeq x y hx' hy, hcBeq x z hx' hz]
      exact hcB ⟨hxy, hx', hy⟩ ⟨hxz, hx', hz⟩ hyz
  · rw [sum_colorDegree_sideGraph hside c cA hcAeq l,
      sum_colorDegree_sideGraph hsideC c cB hcBeq l, hcAs l, hcBs l]
    have h1 := div_le_eqSize e k l
    have h2 := eqSize_le_div_add_one e k l
    refine ⟨rfl, ?_, ?_⟩ <;> omega

end Sides

end MathlibExt.Combinatorics.QuasirandomOneFactorization
