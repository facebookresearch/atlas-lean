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

end GadgetBlocking

end FourFiveColouring
