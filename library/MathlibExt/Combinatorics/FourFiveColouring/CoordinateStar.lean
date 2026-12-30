/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.StratumSurvival
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Count stars of graph-edge and vertex-colour coordinates, not neighbours of a fixed gadget. -/

@[expose] public section

namespace FourFiveColouring

namespace CoordinateStar

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare JointOverlap
open RequestRows OldColouring

/-- **Coordinates of the triangle packing.** A coordinate is either a finite subset of the vertex
set $V$ or a copy $(v,i)\in V\times C$. Among the first kind, only two-element sets occur in a
label's support.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
abbrev Coord (V C : Type*) := Finset V ⊕ (V × C)

/-- **Labels through a support coordinate.** In a catalogue $H$, the star of $x$ consists of
exactly the labels $g\in H$ whose support contains $x$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def star {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (Label V C)) (x : Coord V C) :=
  H.filter fun b => x ∈ (chart V C).support b

/- All eight support coordinates of a surviving gadget are uncovered by the selections. -/
private theorem uncovered {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H N Z : Finset (Label V C))
    {e : Label V C} (he : e ∈ live (chart V C).support (system B) M H N Z) {x : Coord V C}
    (hx : x ∈ (chart V C).support e) : Disjoint (star H x) N := by
  classical
  simp only [live,mem_filter] at he
  exact disjoint_left.mpr fun b hb hN => disjoint_left.mp (he.2.2.1 b hN) hx (mem_filter.mp hb).2

/-- **Subtracting the whole star from one blocker family.** If $b$ belongs to the star $J$ at $x$,
all of $J$ lies in its single-blocker family $K(b)$, so $|K(b)\setminus J|+|J|=|K(b)|$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem subtract_exact {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (Label V C))
    (x : Coord V C) {b : Label V C} (hb : b ∈ star H x) :
    let K := killers (chart V C).support (system B) M H b
    (K \ star H x).card + (star H x).card = K.card := by
  classical
  apply card_sdiff_add_card_eq_card
  intro g hg
  simp only [killers,mem_filter]
  exact ⟨(mem_filter.mp hg).1,Or.inr (Or.inl (not_disjoint_iff.mpr
    ⟨x,(mem_filter.mp hb).2,(mem_filter.mp hg).2⟩))⟩

private theorem rev {E T : Type*} [DecidableEq E] (s : E → Finset T) (C : Finset (Finset E))
    (M H : Finset E) {b g : E} (hb : b ∈ H) (hg : g ∈ killers s C M H b) :
    b ∈ killers s C M H g := by
  classical
  simp only [killers,mem_filter] at hg ⊢
  rcases hg.2 with rfl | h | h
  · exact ⟨hb,Or.inl rfl⟩
  · exact ⟨hb,Or.inr (Or.inl (fun d => h d.symm))⟩
  · exact ⟨hb,Or.inr (Or.inr (by rwa [pair_comm]))⟩

/-- **Column count after removing a coordinate star.** For any old matching on $n$ vertices with
at most $n$ colours and any star $J$, a label $g$ belongs to $K(b)\setminus J$ for at most
$1560n^2$ members $b\in J$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem outside_column {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (x : Coord V C) (g : Label V C) :
    ((star H x).filter fun b => g ∈ killers (chart V C).support (system B) M H b \ star H x).card ≤
      1560 * Fintype.card V ^ 2 := by
  classical
  let s := (chart V C).support
  let K := killers s (system B) M H
  let J := (star H x).filter (fun b => g ∈ K b \ star H x)
  by_cases hj : J.Nonempty
  · obtain ⟨b,hb⟩ := hj
    obtain ⟨_,memG⟩ := mem_filter.mp hb
    obtain ⟨hbk,notStar⟩ := mem_sdiff.mp memG
    have hgH : g ∈ H := by simp only [K,killers,mem_filter] at hbk; exact hbk.1
    have notx : x ∉ s g := fun h => notStar (mem_filter.mpr ⟨hgH,h⟩)
    let A := H.filter (fun f => x ∈ s f ∧ ¬ Disjoint (s g) (s f))
    let D := (via (colour M) H g).filter (fun f => x ∈ s f)
    have sub : J ⊆ A ∪ D := by
      intro f hf
      obtain ⟨hfS,ho⟩ := mem_filter.mp hf
      obtain ⟨hfH,hx⟩ := mem_filter.mp hfS
      have hK := rev s (system B) M H hfH (mem_sdiff.mp ho).1
      rcases mem_union.mp (killers_subset B H M hm g hK) with ha | hd
      · exact mem_union_left _ (mem_filter.mpr ⟨hfH,hx,(mem_filter.mp ha).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,hx⟩)
    have hD := row_capacity (degree_le_two hm) (symmetric hm) hk H g x
    exact (card_le_card sub).trans ((card_union_le ..).trans
      ((Nat.add_le_add (rooted_overlap H hk g x notx) hD).trans_eq (by ring)))
  · change J.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hj,card_empty]; exact Nat.zero_le _

/-- **Direct blockers compared with the sum of eight stars.** In any catalogue on $n$ vertices
with at most $n$ colours, the sum of the star sizes at a label's support coordinates lies between
its direct-blocker count and that count plus $384n^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem direct_bounds {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (b : Label V C) :
    (direct H b).card ≤ ∑ x ∈ (chart V C).support b, (star H x).card ∧
    (∑ x ∈ (chart V C).support b, (star H x).card) ≤
      (direct H b).card + 384 * Fintype.card V ^ 2 := by
  classical
  let s := (chart V C).support
  have bound (S : Finset (Coord V C)) (hS : S ⊆ s b) :
      (∑ x ∈ S, (star H x).card) ≤
        (S.biUnion (star H)).card + S.card * (48 * Fintype.card V ^ 2) := by
    induction S using Finset.induction with
    | empty => simp
    | insert x S hn ih =>
      have hsz := card_le_card hS
      have sz : (s b).card = 8 := by rw [show s b = _ from support_eq b,
        MarkedTriangleDegrees.card_gadgetSupport b.three b.inside b.different]
      have small : S.card ≤ 8 := by rw [card_insert_of_notMem hn,sz] at hsz; omega
      have cap (p : Coord V C) (hp : p ∈ S) :
          (star H x ∩ star H p).card ≤ 6 * Fintype.card V ^ 2 := by
        apply (card_le_card (t := H.filter (fun f => x ∈ s f ∧ p ∈ s f)) ?_).trans
          (support_codegree H hk (fun h => hn (h ▸ hp)))
        intro f hf
        obtain ⟨ha,hb⟩ := mem_inter.mp hf
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
      have sub : star H x ∩ S.biUnion (star H) ⊆ S.biUnion (fun p => star H x ∩ star H p) := by
        intro f hf
        obtain ⟨hx,hf'⟩ := mem_inter.mp hf
        obtain ⟨p,hp,hb⟩ := mem_biUnion.mp hf'
        exact mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨hx,hb⟩⟩
      have overlap := (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ cap).trans
        (Nat.mul_le_mul_right _ small))
      have hb := ih (fun _ h => hS (mem_insert_of_mem h))
      have eq := card_union_add_card_inter (star H x) (S.biUnion (star H))
      rw [sum_insert hn,biUnion_insert,card_insert_of_notMem hn,Nat.add_mul]
      omega
  have eq : (s b).biUnion (star H) = direct H b := by
    ext f
    simp only [mem_biUnion,star,mem_filter,direct,not_disjoint_iff]
    exact ⟨fun ⟨p,he,hH,hp⟩ => ⟨hH,p,he,hp⟩,fun ⟨hH,p,he,hp⟩ => ⟨p,he,hH,hp⟩⟩
  have hu := card_biUnion_le (s := s b) (t := star H)
  have h := bound (s b) Subset.rfl
  rw [eq] at hu h
  have hs : (s b).card = 8 := by rw [show s b = _ from support_eq b,
    MarkedTriangleDegrees.card_gadgetSupport b.three b.inside b.different]
  rw [hs] at h
  exact ⟨hu,h.trans_eq (by ring)⟩

end CoordinateStar

attribute [inherit_doc CoordinateStar.star] CoordinateStar.star.eq_1

end FourFiveColouring
