/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RequestRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Shared hits involving a support overlap

For disjoint candidate labels, a common direct blocker meets two different support vertices.
If one hit is direct and the other is via a residual alternating conflict, sum the support
capacity of the conflict-neighbour row over the eight support vertices of the first label.
-/

@[expose] public section

namespace FourFiveColouring

namespace JointOverlap

open Finset TriangleIncidence MarkedTriangleIncidence MarkedTriangleDegrees RequestRows
open AlternatingThreats

/-- **Direct support blockers.** In the available catalogue $H$, the direct blockers of $e$ are
exactly those labels whose support meets the support of $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def direct {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (Label V C)) (e : Label V C) :=
  H.filter fun h => ¬ Disjoint ((chart V C).support e) ((chart V C).support h)

/-- **Cover by support blockers and colour requests.** For a catalogue $H$ with an old colour
assignment, take the union of the direct support blockers of $e$ and its request neighbours inside
$H$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def blockers {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (H : Finset (Label V C)) (e : Label V C) := direct H e ∪ via F H e

private theorem sup8 {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C) :
    ((chart V C).support e).card = 8 := by
      rw [support_eq,card_gadgetSupport e.three e.inside e.different]

/-- **Common direct blockers of disjoint roots.** With $n$ vertices and at most $n$ colours, two
labels with disjoint supports have at most $384n^2$ common direct blockers in any catalogue $H$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem both_direct {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) {e f : Label V C}
    (hdis : Disjoint ((chart V C).support e) ((chart V C).support f)) :
    (direct H e ∩ direct H f).card ≤ 384 * Fintype.card V ^ 2 := by
  classical
  let G := chart V C
  let row (v : Finset V ⊕ (V × C)) := H.filter fun b => v ∈ G.support b ∧
    ¬ Disjoint (G.support f) (G.support b)
  refine (card_le_card (t := (G.support e).biUnion row) ?_).trans
    ((card_biUnion_le_card_mul _ _ (48 * Fintype.card V ^ 2) ?_).trans_eq ?_)
  · intro b hb
    obtain ⟨hl,hr⟩ := mem_inter.mp hb
    obtain ⟨bH,he⟩ := mem_filter.mp hl
    obtain ⟨v,hv,hb'⟩ := not_disjoint_iff.mp he
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨bH,hb',(mem_filter.mp hr).2⟩⟩
  · intro v hv
    exact rooted_overlap H hk f v (disjoint_left.mp hdis hv)
  · rw [show (G.support e).card = 8 from sup8 e]; ring

/-- **Direct blockers meeting a request neighbourhood.** On $n$ vertices with at most $n$ colours,
suppose the old colouring is symmetric and monochromatic degrees are at most two. For any two
roots the intersection of the first direct-blocker set and the second request-neighbour set has
size at most $12096n^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem direct_via {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ x j, (nbr F x j).card ≤ 2) (hs : ∀ x y, F x y = F y x)
    (hk : Fintype.card C ≤ Fintype.card V) (H : Finset (Label V C)) (e f : Label V C) :
    (direct H e ∩ via F H f).card ≤ 12096 * Fintype.card V ^ 2 := by
  classical
  let G := chart V C
  let row (v : Finset V ⊕ (V × C)) := (via F H f).filter fun b => v ∈ G.support b
  refine (card_le_card (t := (G.support e).biUnion row) ?_).trans
    ((card_biUnion_le_card_mul _ _ _ (fun v _ => row_capacity hd hs hk H f v)).trans_eq ?_)
  · intro b hb
    obtain ⟨hl,hr⟩ := mem_inter.mp hb
    obtain ⟨v,hv,hb'⟩ := not_disjoint_iff.mp (mem_filter.mp hl).2
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hr,hb'⟩⟩
  · rw [show (G.support e).card = 8 from sup8 e]; ring

private theorem spread {E : Type*} [DecidableEq E] (a b c d : Finset E) :
    (a ∪ b) ∩ (c ∪ d) ⊆ ((a ∩ c ∪ a ∩ d) ∪ (c ∩ b)) ∪ (b ∩ d) := by
  intro x hx
  simp only [mem_inter,mem_union] at hx ⊢
  tauto

/- For two disjoint labels, all common hits other than the double-conflict term account
for at most `24576n²` possible blockers per tuple. -/
private theorem joint_le {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ x j, (nbr F x j).card ≤ 2) (hs : ∀ x y, F x y = F y x)
    (hk : Fintype.card C ≤ Fintype.card V) (H : Finset (Label V C)) {e f : Label V C}
    (hdis : Disjoint ((chart V C).support e) ((chart V C).support f)) :
    (blockers F H e ∩ blockers F H f).card ≤
      24576 * Fintype.card V ^ 2 + (via F H e ∩ via F H f).card := by
  classical
  let D := direct H
  let A := via F H
  have hsub := spread (D e) (A e) (D f) (A f)
  refine (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right ?_ _))
  refine (card_union_le ..).trans ((Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (both_direct H hk hdis) (direct_via hd hs hk H e f)))
    (direct_via hd hs hk H f e)).trans_eq ?_)
  ring

/- Every direct-blocker list has at most eight times the available support capacity. -/
private theorem direct_size {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (Label V C))
    (e : Label V C) {d : ℕ} (hD : (chart V C).Cap H d) : (direct H e).card ≤ 8 * d := by
  classical
  let row (p : Finset V ⊕ (V × C)) := H.filter fun f => p ∈ (chart V C).support f
  refine (card_le_card (t := ((chart V C).support e).biUnion row) ?_).trans
    ((card_biUnion_le_card_mul _ _ d (fun p _ => hD p)).trans_eq (by rw [sup8]))
  intro f hf
  obtain ⟨hH,hD'⟩ := mem_filter.mp hf
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hD'
  exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hH,hp'⟩⟩

/-- **Cubic size bound on the blocker cover.** For $n$ vertices, at most $n$ colours and
monochromatic outgoing degrees bounded by two, the union of direct blockers and request neighbours
of a root in any catalogue has size at most $696n^3$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem blockers_size {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ x j, (nbr F x j).card ≤ 2) (hk : Fintype.card C ≤ Fintype.card V)
    (H : Finset (Label V C)) (e : Label V C) :
      (blockers F H e).card ≤ 696 * Fintype.card V ^ 3 := by
  refine (card_union_le ..).trans ((Nat.add_le_add (direct_size H e (full_capacity H hk))
    (row_size hd hk H e)).trans_eq ?_)
  ring

/- Within the available family, the blocker cover is symmetric. -/
private theorem blockers_reverse {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C]
    (F : V → V → Option C) {H : Finset (Label V C)} {e f : Label V C} (he : e ∈ H)
    (hf : f ∈ blockers F H e) : e ∈ blockers F H f := by
  classical
  rcases mem_union.mp hf with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨he,fun d => (mem_filter.mp h).2 d.symm⟩)
  · exact mem_union_right _ (reverse F he h)

end JointOverlap

attribute [inherit_doc JointOverlap.direct] JointOverlap.direct.eq_1

end FourFiveColouring
