/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Edge-colour assignments completing an alternating four-cycle

Given one proposed edge and two old coloured edges, list possible assignments to the fourth
edge, both opposite and adjacent to the proposal. The lists overcount by allowing coincident
vertices. A bound on the old degree in each colour controls their size, including the subsets
that agree with a prescribed underlying edge or vertex-colour incidence.
-/

@[expose] public section

namespace FourFiveColouring

namespace AlternatingThreats

open Finset

/-- **Neighbours in one colour.** For a finite vertex set and a possibly incomplete assignment
$F$, the neighbourhood $N_j(a)$ consists of the vertices $v$ with $F(a,v)=j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def nbr {V C : Type*} [Fintype V] [DecidableEq C] (F : V → V → Option C) (a : V) (j : C) :
    Finset V := univ.filter fun v => F a v = some j

/-- **Opposite-edge requests with fixed connector colour.** For the proposed colour $i$ on $ab$
and connector colour $j$, request $(\{u,v\},i)$ for all $u\in N_j(a)$ and $v\in N_j(b)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def oppBranch {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i j : C) : Finset (Finset V × C) :=
  ((nbr F a j) ×ˢ (nbr F b j)).image fun p => ({p.1,p.2},i)

/-- **Adjacent-edge requests with fixed connector colour.** Given the ordered pair $ab$ and
proposed colour $i$, request $(\{a,v\},j)$ whenever some $z\in N_j(b)$ satisfies $v\in N_i(z)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def adjBranch {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i j : C) : Finset (Finset V × C) :=
  (nbr F b j).biUnion fun z => (nbr F z i).image fun v => ({a,v},j)

/-- **Union of opposite-edge requests.** For the proposed colour $i$ on $ab$, take the union of
the opposite-edge requests over all possible connector colours $j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def opposite {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) := univ.biUnion (oppBranch F a b i)

/-- **Union of adjacent-edge requests.** For the proposed colour $i$ on the ordered pair $ab$,
take the union of the adjacent-edge requests in that orientation over all connector colours $j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def adjacent {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) := univ.biUnion (adjBranch F a b i)

/-- **Assignments requested by a proposed edge colour.** For $ab$ with proposed colour $i$, take
all opposite-edge requests and all adjacent-edge requests in both orientations of $ab$. Repeated
requests are counted only once.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def requests {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) :=
  opposite F a b i ∪ adjacent F a b i ∪ adjacent F b a i

private theorem opp_card {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i j : C) :
    (oppBranch F a b i j).card ≤ 4 :=
  card_image_le.trans ((card_product ..).le.trans (Nat.mul_le_mul (hd a j) (hd b j)))

private theorem adj_card {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i j : C) :
    (adjBranch F a b i j).card ≤ 4 :=
  (card_biUnion_le_card_mul _ _ 2 (fun z _ => card_image_le.trans (hd z i))).trans
    (Nat.mul_le_mul_right 2 (hd b j))

/-- **Total number of distinct requests.** On a finite graph with $k$ colours, if each vertex has
at most two outgoing neighbours of any one colour, a proposed edge colour generates at most $12k$
distinct requests.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_requests {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i : C) :
    (requests F a b i).card ≤ 12 * Fintype.card C := by
  have base := card_biUnion_le_card_mul univ _ 4 (fun j _ => opp_card hd a b i j)
  have left := card_biUnion_le_card_mul univ _ 4 (fun j _ => adj_card hd a b i j)
  have right := card_biUnion_le_card_mul univ _ 4 (fun j _ => adj_card hd b a i j)
  unfold requests opposite adjacent
  refine (card_union_le (s := _) (t := _)).trans ?_
  refine (Nat.add_le_add ((card_union_le (s := _) (t := _)).trans (Nat.add_le_add base left))
    right).trans ?_
  rw [card_univ]; omega

private def select {C A : Type*} (key : Option C) (row : C → Finset A) : Finset A :=
  match key with
  | none => ∅
  | some i => row i

private theorem select_le {C A : Type*} (key : Option C) (row : C → Finset A) (k : ℕ)
    (h : ∀ j, (row j).card ≤ k) : (select key row).card ≤ k := by
  cases key <;> simp [select, h]

private theorem opp_copy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i : C) (y : V) (L : C) :
    ((opposite F a b i).filter fun p => y ∈ p.1 ∧ p.2 = L).card ≤ 8 := by
  let row := oppBranch F a b i
  have cover : ((opposite F a b i).filter fun p => y ∈ p.1 ∧ p.2 = L) ⊆
      select (F a y) row ∪ select (F b y) row := by
    intro p hp
    obtain ⟨hopp, hy, _⟩ := mem_filter.mp hp
    obtain ⟨j, _, hrow⟩ := mem_biUnion.mp hopp
    obtain ⟨⟨u,v⟩, huv, heq⟩ := mem_image.mp hrow
    have hau := (mem_filter.mp (mem_product.mp huv).1).2
    have hbv := (mem_filter.mp (mem_product.mp huv).2).2
    subst p
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_union_left _ (by rw [hau]; exact hrow)
    · exact mem_union_right _ (by rw [hbv]; exact hrow)
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add (select_le _ row 4 (opp_card hd a b i)) (select_le _ row 4
      (opp_card hd a b i))))

private theorem adj_copy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i : C) (y : V) (L : C) :
    ((adjacent F a b i).filter fun p => y ∈ p.1 ∧ p.2 = L).card ≤ 4 := by
  refine (card_le_card (t := adjBranch F a b i L) ?_).trans (adj_card hd a b i L)
  intro p hp
  obtain ⟨hadj, _, hcol⟩ := mem_filter.mp hp
  obtain ⟨j, _, hrow⟩ := mem_biUnion.mp hadj
  obtain ⟨z, _, hpair⟩ := mem_biUnion.mp hrow
  obtain ⟨v, _, heq⟩ := mem_image.mp hpair
  have hj : j = L := (congrArg Prod.snd heq).trans hcol
  exact hj ▸ hrow

/-- **Requests using a specified vertex-colour copy.** If every monochromatic outgoing degree is
at most two, at most $16$ requests from a fixed proposed edge colour specify a given colour and
include a given vertex.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem requests_at_copy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (a b : V) (i : C) (y : V) (L : C) :
    ((requests F a b i).filter fun p => y ∈ p.1 ∧ p.2 = L).card ≤ 16 := by
  simp only [requests, filter_union]
  exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (opp_copy hd a b i y L) (adj_copy hd a b i y L))) (adj_copy hd b a i y L))

private theorem opp_edge {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) (D : Finset V) :
    ((opposite F a b i).filter fun p => p.1 = D).card ≤ 1 := by
  refine (card_le_card (t := {(D,i)}) ?_).trans (card_singleton _).le
  intro p hp
  obtain ⟨hopp,hD⟩ := mem_filter.mp hp
  obtain ⟨_, _, hr⟩ := mem_biUnion.mp hopp
  obtain ⟨_, _, heq⟩ := mem_image.mp hr
  exact mem_singleton.mpr (Prod.ext hD (congrArg Prod.snd heq).symm)

private theorem adj_edge {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (hs : ∀ a b, F a b = F b a)
    (a b : V) (i : C) (D : Finset V) (hD : D.card = 2) :
    ((adjacent F a b i).filter fun p => p.1 = D).card ≤ 4 := by
  let L (z : V) := select (F b z) fun j => {(D,j)}
  let U (v : V) := (nbr F v i).biUnion L
  have hU (v : V) : (U v).card ≤ 2 := by
    have h := card_biUnion_le_card_mul (nbr F v i) L 1 (fun z _ =>
      select_le (F b z) _ 1 (fun _ => (card_singleton _).le))
    simpa only [mul_one] using h.trans (Nat.mul_le_mul_right 1 (hd v i))
  refine (card_le_card (t := D.biUnion U) ?_).trans
    ((card_biUnion_le_card_mul D U 2 (fun v _ => hU v)).trans_eq (by rw [hD]))
  intro p hp
  obtain ⟨hadj,hpD⟩ := mem_filter.mp hp
  obtain ⟨j, _, hr⟩ := mem_biUnion.mp hadj
  obtain ⟨z, hz, hImage⟩ := mem_biUnion.mp hr
  obtain ⟨v, hvOld, heq⟩ := mem_image.mp hImage
  have hzv : F z v = some i := (mem_filter.mp hvOld).2
  subst p
  have hEdge : {a,v} = D := hpD
  apply mem_biUnion.mpr ⟨v, hEdge ▸ (by simp), ?_⟩
  apply mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, (hs v z).trans hzv⟩, ?_⟩
  simp [L, (mem_filter.mp hz).2, select, hEdge]

/-- **Requests on a specified graph edge.** For a symmetric assignment with every monochromatic
degree at most two, at most $9$ requests from one proposed edge colour have a prescribed
two-element vertex set as their underlying edge.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem requests_at_edge {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ a j, (nbr F a j).card ≤ 2) (hs : ∀ a b, F a b = F b a)
    (a b : V) (i : C) (D : Finset V) (hD : D.card = 2) :
    ((requests F a b i).filter fun p => p.1 = D).card ≤ 9 := by
  simp only [requests, filter_union]
  exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (opp_edge F a b i D) (adj_edge hd hs a b i D hD))) (adj_edge hd hs b a i D hD))

/-- **Membership of an opposite-edge request.** If $F(a,u)=F(b,v)=j$, proposing colour $i$ on $ab$
includes the request for colour $i$ on $\{u,v\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem opposite_mem {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} {a b u v : V} {j : C} (i : C)
    (hau : F a u = some j) (hbv : F b v = some j) : ({u,v},i) ∈ requests F a b i := by
  apply mem_union_left _ (mem_union_left _ ?_)
  exact mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨(u,v), mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hau⟩,mem_filter.mpr ⟨mem_univ _,hbv⟩⟩, rfl⟩⟩

/-- **Membership of an adjacent-edge request.** If $F(b,z)=j$ and $F(z,v)=i$, proposing colour $i$
on $ab$ includes the request for colour $j$ on $\{a,v\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem adjacent_mem {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (a : V) {b z v : V} {i j : C}
    (hbz : F b z = some j) (hzv : F z v = some i) : ({a,v},j) ∈ requests F a b i := by
  apply mem_union_left _ (mem_union_right _ ?_)
  exact mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hbz⟩,
    mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,hzv⟩,rfl⟩⟩⟩

end AlternatingThreats

attribute [inherit_doc AlternatingThreats.requests] AlternatingThreats.requests.eq_1

end FourFiveColouring
