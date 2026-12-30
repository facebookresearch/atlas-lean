/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AlternatingThreats
public import MathlibExt.Combinatorics.FourFiveColouring.GadgetPins
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gadget bounds for residual alternating conflicts

A coloured-edge request pins two graph vertices and one colour of a gadget. A second pin,
either a graph edge or a vertex-colour copy, usually fixes another vertex or colour. The few
requests on which it fixes neither are counted separately using the old colouring.
-/

@[expose] public section

namespace FourFiveColouring

namespace GadgetBlocking

open Finset AlternatingThreats GadgetPins

private theorem sum_exceptional {X A : Type*} [DecidableEq A] (R : Finset X) (Q : X → Finset A)
    (p : X → Prop) [DecidablePred p] (c d : ℕ)
    (h : ∀ x ∈ R, (Q x).card ≤ c + if p x then d else 0) :
    (R.biUnion Q).card ≤ R.card * c + (R.filter p).card * d := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_add_distrib, ← sum_filter]
  simp

/-- **Candidate completions through a copy coordinate.** For a proposed colour on $ab$ and a fixed
copy $(y,L)$, take the union over requests $(D,j)$ with $|D|=2$ of the marked labels containing
vertices $D\cup\{y\}$ and colours $\{j,L\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def atCopy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) (y : V) (L : C) : Finset (Label V C) :=
  ((requests F a b i).filter fun r => r.1.card = 2).biUnion fun r => pinned (insert y r.1) {L,r.2}

/-- **Quadratic bound on completions through a copy.** For $n$ vertices, at most $n$ colours and
monochromatic outgoing degrees at most two, the candidates for a fixed proposed edge colour and a
fixed vertex-colour copy number at most $168n^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_atCopy {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ u j, (nbr F u j).card ≤ 2) (hk : Fintype.card C ≤ Fintype.card V)
    (a b : V) (i : C) (y : V) (L : C) : (atCopy F a b i y L).card ≤ 168 * Fintype.card V ^ 2 := by
  let n := Fintype.card V
  let R := (requests F a b i).filter fun r => r.1.card = 2
  have hR : R.card ≤ 12 * n := (card_filter_le ..).trans
    ((card_requests hd a b i).trans (Nat.mul_le_mul_left _ hk))
  let p (r : Finset V × C) := y ∈ r.1 ∧ r.2 = L
  have hP : (R.filter p).card ≤ 16 := (card_le_card
    (filter_subset_filter p (filter_subset _ _))).trans (requests_at_copy hd a b i y L)
  refine (sum_exceptional R _ p (6 * n) (6 * n ^ 2) ?_).trans ?_
  · intro r hr
    have hc := (mem_filter.mp hr).2
    apply (card_pinned (insert y r.1) {L,r.2}).trans
    by_cases hy : y ∈ r.1 <;> by_cases hL : r.2 = L
    all_goals simp [p, hy, hL, hc, card_insert_of_notMem, Ne.symm, n]
    all_goals nlinarith [Nat.mul_le_mul_left (Fintype.card V) hk,
        (Fintype.card_pos_iff.mpr ⟨y⟩ : 0 < Fintype.card V)]
  · have h := Nat.add_le_add (Nat.mul_le_mul_right (6 * n) hR) (Nat.mul_le_mul_right (6 * n ^ 2) hP)
    nlinarith only [h]

/-- **Candidate completions through prescribed vertices.** For a proposed colour on $ab$ and
prescribed vertex set $B$, take the union over requests $(D,j)$ with $|D|=2$ of the marked labels
containing all vertices in $B\cup D$ and colour $j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def atEdge {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) (i : C) (B : Finset V) : Finset (Label V C) :=
  ((requests F a b i).filter fun r => r.1.card = 2).biUnion fun r => pinned (B ∪ r.1) {r.2}

/-- **Quadratic bound on completions through an edge.** For a symmetric old colouring on $n$
vertices with at most $n$ colours and monochromatic degrees at most two, the candidates with a
prescribed two-vertex edge and a fixed proposed edge colour number at most $126n^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_atEdge {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ u j, (nbr F u j).card ≤ 2) (hs : ∀ u v, F u v = F v u)
    (hk : Fintype.card C ≤ Fintype.card V) (a b : V) (i : C) (B : Finset V) (hB : B.card = 2) :
    (atEdge F a b i B).card ≤ 126 * Fintype.card V ^ 2 := by
  let n := Fintype.card V
  let R := (requests F a b i).filter fun r => r.1.card = 2
  let p (r : Finset V × C) := r.1 = B
  have hR : R.card ≤ 12 * n := (card_filter_le ..).trans
    ((card_requests hd a b i).trans (Nat.mul_le_mul_left _ hk))
  have hP : (R.filter p).card ≤ 9 := (card_le_card
    (filter_subset_filter p (filter_subset _ _))).trans (requests_at_edge hd hs a b i B hB)
  refine (sum_exceptional R _ p (6 * n) (6 * n ^ 2) ?_).trans ?_
  · intro r hr
    have hc := (mem_filter.mp hr).2
    refine (card_pinned (B ∪ r.1) {r.2}).trans ?_
    by_cases he : r.1 = B
    · simp [p, he, hB, n]
      nlinarith [Nat.mul_le_mul_left (Fintype.card V) hk]
    · have hlt : B ⊂ B ∪ r.1 := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun eq =>
        he (eq_of_subset_of_card_le (eq ▸ subset_union_right) (by omega))⟩
      have hh := card_lt_card hlt
      have hz : 3 - (B ∪ r.1).card = 0 := by omega
      simpa [p,he,hz,n] using Nat.mul_le_mul_left 6 hk
  · have h := Nat.add_le_add (Nat.mul_le_mul_right (6 * n) hR) (Nat.mul_le_mul_right (6 * n ^ 2) hP)
    nlinarith only [h]

/- For a given first label, take blockers with a colour at `y` from the first palette. All
vertex orders and both colours on the first triangle are admitted to give an upper cover. -/
private def secondLabels {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (y : V) (e : Label V C) : Finset (Label V C) :=
  e.1.1.biUnion fun a => e.1.1.biUnion fun b => e.1.2.biUnion fun i =>
    e.1.2.biUnion fun L => atCopy F a b i y L

/- Ordered pairs in the incompatibility upper cover at two fixed anchor vertices. -/
private def pairCover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (x y : V) : Finset (Label V C × Label V C) :=
  (pinned {x} (∅ : Finset C)).biUnion fun e => (secondLabels F y e).image (e, ·)

/- With at most `n` colours and old colour degrees at most two, the two-anchor ordered
incompatibility cover has at most `36288 n⁶` pairs of marked gadget labels. -/
private theorem card_pairCover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} (hd : ∀ u j, (nbr F u j).card ≤ 2) (hk : Fintype.card C ≤ Fintype.card V)
    (x y : V) : (pairCover F x y).card ≤ 36288 * Fintype.card V ^ 6 := by
  let n := Fintype.card V
  have hroot : (pinned {x} (∅ : Finset C)).card ≤ 6 * n ^ 4 := by
    have h := card_pinned {x} (∅ : Finset C)
    simp only [card_singleton, card_empty, Nat.sub_zero] at h
    calc
      _ ≤ 6 * n ^ 2 * Fintype.card C ^ 2 := h
      _ ≤ 6 * n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)
      _ = _ := by ring
  unfold pairCover
  refine (card_biUnion_le_card_mul _ _ (6048 * n ^ 2) ?_).trans ?_
  · intro e he
    obtain ⟨t,ht,hm⟩ := mem_biUnion.mp he
    obtain ⟨p,_,rfl⟩ := mem_image.mp hm
    obtain ⟨hv,hc⟩ := mem_product.mp ht
    have hv' := (mem_powersetCard.mp (mem_filter.mp hv).1).2
    have hc' := (mem_powersetCard.mp (mem_filter.mp hc).1).2
    apply card_image_le.trans
    unfold secondLabels
    apply (card_biUnion_le_card_mul _ _ _ (fun a _ => card_biUnion_le_card_mul _ _ _
      (fun b _ => card_biUnion_le_card_mul _ _ _ (fun i _ => card_biUnion_le_card_mul _ _ _
        (fun L _ => card_atCopy hd hk a b i y L))))).trans
    dsimp only
    rw [hv', hc']; dsimp [n]; omega
  · exact (Nat.mul_le_mul_right _ hroot).trans_eq (by ring)

/- A pinned candidate containing a two-vertex request at the common colour pin lies in the
ordered pair cover, when the first candidate is rooted at `x` and supplies the proposed edge. -/
private theorem mem_pairCover {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) {x y a b : V} {i L : C} {e f : Label V C} {r : Finset V × C}
    (he : e ∈ pinned {x} (∅ : Finset C)) (ha : a ∈ e.1.1) (hb : b ∈ e.1.1)
    (hi : i ∈ e.1.2) (hL : L ∈ e.1.2) (hr : r ∈ requests F a b i) (hcard : r.1.card = 2)
    (hf : f ∈ pinned (insert y r.1) {L,r.2}) : (e,f) ∈ pairCover F x y := by
  refine mem_biUnion.mpr ⟨e, he, mem_image.mpr ⟨f, ?_, rfl⟩⟩
  exact mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, mem_biUnion.mpr ⟨i, hi,
    mem_biUnion.mpr ⟨L, hL, mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hr,hcard⟩, hf⟩⟩⟩⟩⟩

end GadgetBlocking

end FourFiveColouring
