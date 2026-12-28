/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting marked triangles with prescribed vertices and colours

A marked triangle is encoded by its three-element carrier and two-element palette, together
with a marked vertex and a primary colour. Fixing vertices or colours reduces the number of
remaining choices by reducing the size of the subset still to be supplied.
-/

@[expose] public section

namespace FourFiveColouring

namespace GadgetPins

open Finset

/-- **Uniform sets containing specified elements.** For a finite ground set $X$, take the family
$\{S\subseteq X:|S|=m,\ A\subseteq S\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def containing {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (A : Finset X) : Finset (Finset X) :=
  (univ.powersetCard m).filter (A ⊆ ·)

private theorem card_containing {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (A : Finset X) :
    (containing m A).card ≤ (Fintype.card X) ^ (m - A.card) := by
  classical
  calc
    _ ≤ ((univ : Finset X).powersetCard (m - A.card)).card := by
      apply card_le_card_of_injOn (fun t => t \ A)
      · intro t ht
        obtain ⟨hm, hA⟩ := mem_filter.mp ht
        exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_sdiff_of_subset hA,
          (mem_powersetCard.mp hm).2]⟩
      · intro t ht s hs heq
        have h₁ := (mem_filter.mp ht).2
        have h₂ := (mem_filter.mp hs).2
        simpa [sdiff_union_self_eq_union, union_eq_left.mpr h₁, union_eq_left.mpr h₂]
          using congrArg (· ∪ A) heq
    _ ≤ _ := by rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow ..

/-- **Vertex and colour carriers with marks.** A candidate label is $((T,L),(a,i))$, with $T,L$
finite subsets of the vertex and colour sets and $(a,i)$ a vertex-colour pair. Carrier sizes and
membership of the marks are imposed when selecting the valid labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
abbrev Label (V C : Type*) := (Finset V × Finset C) × (V × C)

/-- **Completions of specified vertices and colours.** Choose a three-element vertex carrier
containing $A$, a two-element colour carrier containing $L$, and marks belonging to their
respective carriers. The resulting labelled choices form the family of completions.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def pinned {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (A : Finset V) (L : Finset C) : Finset (Label V C) :=
  (containing 3 A ×ˢ containing 2 L).biUnion fun t =>
    (t.1 ×ˢ t.2).image fun p => (t,p)

/-- **Counting marked triangles with pins.** On $n$ vertices with $k$ colours, specified vertex
and colour sets $A,L$ belong to at most $6n^{3\dotminus |A|}k^{2\dotminus |L|}$ marked triangles;
subtraction in the exponents stops at zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem card_pinned {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (A : Finset V) (L : Finset C) :
    (pinned A L).card ≤ 6 * Fintype.card V ^ (3 - A.card) * Fintype.card C ^ (2 - L.card) := by
  unfold pinned
  refine (card_biUnion_le_card_mul _ _ 6 ?_).trans ?_
  · intro t ht
    obtain ⟨hv,hc⟩ := mem_product.mp ht
    have hv' := (mem_powersetCard.mp (mem_filter.mp hv).1).2
    have hc' := (mem_powersetCard.mp (mem_filter.mp hc).1).2
    exact card_image_le.trans (by rw [card_product,hv',hc'])
  · rw [card_product]
    exact (Nat.mul_le_mul_right 6 (Nat.mul_le_mul (card_containing 3 A)
      (card_containing 2 L))).trans_eq
      (by ac_rfl)

/- Enlarging either set of prescribed vertices or colours can only shrink the pinned family. -/
private theorem pinned_mono {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {A B : Finset V} {L M : Finset C} (hAB : A ⊆ B) (hLM : L ⊆ M) : pinned B M ⊆ pinned A L := by
  intro g hg
  obtain ⟨t,ht,hl⟩ := mem_biUnion.mp hg
  obtain ⟨htV,htC⟩ := mem_product.mp ht
  obtain ⟨hv,hB⟩ := mem_filter.mp htV
  obtain ⟨hc,hM⟩ := mem_filter.mp htC
  exact mem_biUnion.mpr ⟨t, mem_product.mpr
    ⟨mem_filter.mpr ⟨hv,hAB.trans hB⟩, mem_filter.mpr ⟨hc,hLM.trans hM⟩⟩,hl⟩

end GadgetPins

end FourFiveColouring
