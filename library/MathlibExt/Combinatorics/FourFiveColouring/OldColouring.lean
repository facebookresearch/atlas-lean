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

/-!
# The old colouring of selected edges of a marked-triangle matching

Each original edge has at most one owner. Read its colour from that owner. The matching
also gives the needed maximum degree two in each colour, because each participating label
uses the appropriate vertex-colour copy and has just two neighbours at the vertex.
-/

@[expose] public section

namespace FourFiveColouring

namespace OldColouring

open Finset FiniteNibble TriangleIncidence MarkedTriangleIncidence AlternatingThreats RequestRows

private theorem owner_unique {V C : Type*} [DecidableEq V] [DecidableEq C]
    {M : Finset (Label V C)} (hm : Matching (chart V C).support M) {x y : V}
    {e f : Label V C} (he : e ∈ (chart V C).edge M x y) (hf : f ∈ (chart V C).edge M x y) : e = f :=
  card_le_one.mp ((chart V C).edge_le M ((chart V C).cap_matching M hm) x y) _ he _ hf

/-- **Old colour on an ordered vertex pair.** On $xy$, choose the assigned colour of a selected
label owning that edge if one exists. Otherwise leave the pair uncoloured. For matchings the
choice of owner is unique.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def colour {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    (x y : V) : Option C := by
  classical
  exact if h : ((chart V C).edge M x y).Nonempty then some
    ((chart V C).colour h.choose x y) else none

/-- **A matching preserves the colour of its owner.** If $e\in M$ paints $xy$ in colour $i$ and
$M$ is a matching, the old colour on $xy$ is $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem of_paints {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) {e : Label V C} (he : e ∈ M) {x y : V} {i : C}
    (hp : paints e x y i) : colour M x y = some i := by
  classical
  have he' : e ∈ (chart V C).edge M x y := mem_filter.mpr ⟨he,hp.1,hp.2.1,hp.2.2.1⟩
  have hn : ((chart V C).edge M x y).Nonempty := ⟨e,he'⟩
  unfold colour
  rw [dite_eq_left hn,owner_unique hm hn.choose_spec he',hp.2.2.2]

/-- **Reversing an edge painted by a label.** A label painting $xy$ in colour $i$ also paints $yx$
in colour $i$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem paints_symm {V C : Type*} [DecidableEq V] [DecidableEq C] {e : Label V C}
    {x y : V} {i : C} (he : paints e x y i) : paints e y x i := by
  refine ⟨he.1.symm,he.2.2.1,he.2.1,?_⟩
  simpa only [chart,or_comm] using he.2.2.2

private theorem some_owner {V C : Type*} [DecidableEq V] [DecidableEq C] (M : Finset (Label V C))
    {x y : V} {i : C} (h : colour M x y = some i) : ∃ e ∈ M, paints e x y i := by
  classical
  unfold colour at h
  split at h
  · rename_i hh
    obtain ⟨hm,hxy,hx,hy⟩ := mem_filter.mp hh.choose_spec
    exact ⟨hh.choose,hm,hxy,hx,hy,Option.some.inj h⟩
  · contradiction

/-- **Symmetry of the matching-induced colouring.** For every matching of marked labels, the old
colour on $xy$ equals that on $yx$, including the uncoloured case.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem symmetric {V C : Type*} [DecidableEq V] [DecidableEq C] {M : Finset (Label V C)}
    (hm : Matching (chart V C).support M) (x y : V) : colour M x y = colour M y x := by
  cases h : colour M x y with
  | some i =>
    obtain ⟨e,he,hp⟩ := some_owner M h
    exact (of_paints hm he (paints_symm hp)).symm
  | none =>
    cases h' : colour M y x with
    | none => rfl
    | some i =>
      obtain ⟨e,he,hp⟩ := some_owner M h'
      exact h.symm.trans (of_paints hm he (paints_symm hp))

/-- **Monochromatic degree of a matching.** In the old colouring from any matching on a finite
vertex set, the neighbours of each vertex $x$ in each colour $i$ satisfy $|N_i(x)|\leq2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem degree_le_two {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    {M : Finset (Label V C)} (hm : Matching (chart V C).support M) (x : V) (i : C) :
    (nbr (colour M) x i).card ≤ 2 := by
  classical
  let G := chart V C
  calc
    _ = ∑ y : V, if colour M x y = some i then 1 else 0 := (card_filter ..)
    _ ≤ ∑ y, (G.arm M x y i).card := by
      refine sum_le_sum fun y _ => ?_
      split
      · rename_i hy
        obtain ⟨e,he,hh⟩ := some_owner M hy
        exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,hh.1,hh.2.1,hh.2.2.1⟩,hh.2.2.2⟩⟩
      · exact Nat.zero_le _
    _ ≤ _ := G.arm_colour_le M (G.cap_matching M hm) x i

end OldColouring

end FourFiveColouring
