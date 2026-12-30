/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.OldColouring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Freeze the mixed opposite-edge constraints halfway through a covering process. An old
partner must survive subsequent coverage. A new partner can instead be charged to an edge
newly coloured at one of the two endpoints, with bounded multiplicity. -/

@[expose] public section

namespace FourFiveColouring

namespace MidpointPartners

open Finset FiniteNibble MarkedTriangleIncidence AlternatingThreats

/-- **Possible opposite partners of an edge.** For endpoints $a,b$, take the sets $\{c,d\}$ for
which $ac$ and $bd$ both have the same defined old colour. The definition does not require $c\ne
d$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def partners {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b : V) : Finset (Finset V) :=
  univ.biUnion fun i : C => ((nbr F a i) ×ˢ (nbr F b i)).image (fun p => {p.1, p.2})

/-- **Missing neighbours of a vertex.** The holes at $a$ are all $c\ne a$ for which the old
assignment is undefined on $ac$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def holes {V C : Type*} [Fintype V] [DecidableEq V]
    (F : V → V → Option C) (a : V) := univ.filter fun c => a ≠ c ∧ F a c = none

/-- **Witnesses for opposite partnership.** A set is a partner of $ab$ if and only if it is
$\{c,d\}$ for some $c,d$ and some colour $i$ for which both $ac$ and $bd$ have colour $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem mem_partners {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} {a b : V} {S : Finset V} : S ∈ partners F a b ↔
    ∃ i : C, ∃ c d : V, F a c = some i ∧ F b d = some i ∧ {c, d} = S := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    obtain ⟨p, hp, eq⟩ := mem_image.mp hi
    obtain ⟨hc, hd⟩ := mem_product.mp hp
    exact ⟨i, p.1, p.2, (mem_filter.mp hc).2, (mem_filter.mp hd).2, eq⟩
  · rintro ⟨i, c, d, hc, hd, rfl⟩
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨(c, d), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, mem_filter.mpr ⟨mem_univ _, hd⟩⟩, rfl⟩⟩

/-- **Number of possible opposite partners.** If every vertex has at most two outgoing neighbours
in any one colour of a palette of size $k$, any given pair of endpoints has at most $4k$ distinct
opposite partners.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem total {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (deg : ∀ v i, (nbr F v i).card ≤ 2) (a b : V) :
    (partners F a b).card ≤ 4 * Fintype.card C := by
  refine (card_biUnion_le_card_mul _ _ 4 (fun i _ => card_image_le.trans ?_)).trans_eq ?_
  · rw [card_product]; exact Nat.mul_le_mul (deg a i) (deg b i)
  · rw [card_univ, Nat.mul_comm]

private def branch {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (a b c : V) : Finset (Finset V) :=
  match F a c with
  | none => ∅
  | some i => (nbr F b i).image fun d => {c, d}

private theorem in_branch {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {F : V → V → Option C} {a b c d : V} {i : C} (hc : F a c = some i) (hd : F b d = some i) :
    {c, d} ∈ branch F a b c := by
  rw [branch, hc]
  exact mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩

/-- **Freezing partners before extending a colouring.** Let $G$ extend all defined colours of $F$,
with no defined loops in $G$ and monochromatic degrees at most two in $G$. Inside any test family
$W$, the number of partners of $ab$ under $G$ exceeds that under $F$ by at most twice the sum of
the counts of missing neighbours of $a$ and $b$ under $F$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem freeze {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F G : V → V → Option C) (extends' : ∀ a b i, F a b = some i → G a b = some i)
    (loop : ∀ x, G x x = none) (deg : ∀ v i, (nbr G v i).card ≤ 2) (a b : V)
    (W : Finset (Finset V)) :
    (W ∩ partners G a b).card ≤ (W ∩ partners F a b).card +
      2 * ((holes F a).card + (holes F b).card) := by
  classical
  let born (a b : V) := (holes F a).biUnion (branch G a b)
  have bound (x y : V) : (born x y).card ≤ (holes F x).card * 2 := by
    apply card_biUnion_le_card_mul
    intro c _
    unfold branch
    split
    · simp
    · rename_i i _; exact card_image_le.trans (deg y i)
  have oldOrHole (x c : V) (i : C) (h : G x c = some i) : F x c = some i ∨ c ∈ holes F x := by
    cases eq : F x c with
    | none =>
      right
      refine mem_filter.mpr ⟨mem_univ _, ?_, eq⟩
      rintro rfl; rw [loop] at h; contradiction
    | some f =>
      left; exact (extends' x c f eq).symm.trans h
  have sub : W ∩ partners G a b ⊆ W ∩ partners F a b ∪ born a b ∪ born b a := by
    intro S h
    obtain ⟨hw, hp⟩ := mem_inter.mp h
    obtain ⟨i, c, d, hc, hd, rfl⟩ := mem_partners.mp hp
    rcases oldOrHole a c i hc with ha | ha
    · rcases oldOrHole b d i hd with hb | hb
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
          ⟨hw, mem_partners.mpr ⟨i, c, d, ha, hb, rfl⟩⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨d, hb, pair_comm c d ▸ in_branch hd hc⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨c, ha, in_branch hc hd⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  refine (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left (bound a b) _))
    (bound b a)).trans_eq ?_
  ring

end MidpointPartners

attribute [inherit_doc MidpointPartners.holes] MidpointPartners.holes.eq_1

end FourFiveColouring
