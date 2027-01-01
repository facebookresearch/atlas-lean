/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AlternatingSquare

/-! The original square count and the distinct residual pair count agree only when removing
old labels is injective on the original squares through the root. -/

@[expose] public section

namespace FourFiveColouring

namespace RootedPairs

open Finset FiniteNibble

/-- **Original conflicts leaving a rooted pair.** Select the conflicts $S$ with $e\in S\setminus
M\subseteq H$ and $|S\setminus M|=2$, where $M$ is old and $H$ available. Distinct original
conflicts remain distinct.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def originals {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E) (e : E) :=
  C.filter fun T => e ∈ T \ M ∧ T \ M ⊆ H ∧ (T \ M).card = 2

/-- **Distinct residual pairs through a root.** From all residual conflicts of size two on the
available set $H$, after removing the old selection $M$, take the distinct pairs containing $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def pairs {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E) (e : E) :=
  (residual C M H 2).filter (e ∈ ·)

/-- **Residual pairs as an image.** The distinct residual pairs through $e$ are exactly the images
$S\setminus M$ of the original conflicts leaving a pair through $e$ inside $H$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem pairs_eq_image {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E)
    (e : E) : pairs C M H e = (originals C M H e).image (· \ M) := by
  ext S
  constructor
  · intro h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    obtain ⟨hi,hsub,hcard⟩ := mem_filter.mp hr
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,he,hsub,hcard⟩,rfl⟩
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨hC,he,hsub,hcard⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨T,hC,rfl⟩,hsub,hcard⟩,he⟩

/-- **Removing old labels cannot increase the rooted count.** For any old and available sets, the
number of distinct residual pairs through $e$ is at most the number of original conflicts leaving
such a pair.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem card_pairs_le {E : Type*} [DecidableEq E] (C : Finset (Finset E)) (M H : Finset E)
    (e : E) : (pairs C M H e).card ≤ (originals C M H e).card := by
  rw [pairs_eq_image]
  exact card_image_le

private theorem card_pairs_eq_iff {E : Type*} [DecidableEq E] {C : Finset (Finset E)}
    {M H : Finset E}
    {e : E} : (pairs C M H e).card = (originals C M H e).card ↔
      Set.InjOn (· \ M) ↑(originals C M H e) := by
  rw [pairs_eq_image, card_image_iff]

end RootedPairs

attribute [inherit_doc RootedPairs.originals] RootedPairs.originals.eq_1

end FourFiveColouring
