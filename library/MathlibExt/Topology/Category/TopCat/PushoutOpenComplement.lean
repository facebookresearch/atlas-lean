/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Types.PushoutOutsideRange
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

/-! # Pushout complements and their open subspaces

The imported Type pushout laws retain points outside the attaching image.

For a pushout square of topological spaces with maps `t : X₁ → X₂`,
`l : X₁ → X₃`, `r : X₂ → X₄` and `b : X₃ → X₄`, the map
`X₂ ⊕ X₃ → X₄` induced by `r` and `b` is a quotient map. If an open
set `U ⊆ X₄` has empty inverse image under `r` and its inverse image
under `b` avoids the image of `l`, then `b` restricts to a homeomorphism
from `b⁻¹(U)` to `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u



namespace TopCat

variable {X₁ X₂ X₃ X₄ : TopCat.{u}}
variable {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
variable {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- Suppose `t : X₁ → X₂`, `l : X₁ → X₃`, `r : X₂ → X₄` and
`b : X₃ → X₄` form a pushout square of topological spaces. The induced
map `X₂ ⊕ X₃ → X₄`, equal to `r` on the first summand and to `b` on
the second, is a quotient map. Thus it is surjective, and a subset of
`X₄` is open exactly when its inverse images under both maps are open. -/
theorem isQuotientMap_sumElim_of_isPushout
    (h : IsPushout t l r b) :
    IsQuotientMap (Sum.elim r b : X₂ ⊕ X₃ → X₄) := by
  rw [isQuotientMap_iff]
  refine ⟨(isCoinducing_iff).2 (fun U ↦ ?_), ?_⟩
  · rw [isOpen_sum_iff]
    change (IsOpen (r ⁻¹' U) ∧ IsOpen (b ⁻¹' U)) ↔ IsOpen U
    constructor
    · rintro ⟨hr, hb⟩
      have hcolim : IsOpen U ↔
          ∀ j, IsOpen (h.cocone.ι.app j ⁻¹' U) :=
        TopCat.isOpen_iff_of_isColimit h.cocone h.isColimit U
      rw [hcolim]
      rintro (_ | _ | _)
      · exact hr.preimage t.hom.continuous
      · exact hr
      · exact hb
    · intro hU
      exact ⟨hU.preimage r.hom.continuous, hU.preimage b.hom.continuous⟩
  · intro x
    obtain hx | hx := CategoryTheory.Limits.Types.eq_or_eq_of_isPushout
      (h.map (forget TopCat)) x
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨Sum.inl y, rfl⟩
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨Sum.inr y, rfl⟩

/-- Let `t : X₁ → X₂`, `l : X₁ → X₃`, `r : X₂ → X₄` and
`b : X₃ → X₄` form a pushout square of topological spaces. Suppose
`U ⊆ X₄` is open, `r⁻¹(U)` is empty, and `b⁻¹(U)` is disjoint from
the image of `l`. Then the restriction `b⁻¹(U) → U` is a homeomorphism,
where both spaces carry their subspace topologies. -/
theorem isHomeomorph_restrictPreimage_inr_of_isPushout
    (h : IsPushout t l r b) {U : Set X₄} (hU : IsOpen U)
    (hr : r ⁻¹' U = ∅) (hl : b ⁻¹' U ⊆ (Set.range l)ᶜ) :
    IsHomeomorph (U.restrictPreimage b) := by
  have hinj : Function.Injective (U.restrictPreimage b) := by
    intro x y hxy
    apply Subtype.ext
    apply Types.pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit
      (h.map (forget TopCat)).isColimit (hl x.prop)
    exact congrArg Subtype.val hxy
  -- The preimage of U in the sum lies entirely in the right summand.
  let V := (Sum.elim r b : X₂ ⊕ X₃ → X₄) ⁻¹' U
  have hinr : IsHomeomorph (V.restrictPreimage Sum.inr) := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨IsEmbedding.inr.restrict _, ?_⟩
    rintro ⟨x | y, hx⟩
    · change x ∈ r ⁻¹' U at hx
      rw [hr] at hx
      exact hx.elim
    · exact ⟨⟨y, hx⟩, rfl⟩
  have hq := (isQuotientMap_sumElim_of_isPushout h).restrictPreimage_isOpen hU
  exact isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq.comp hinr.isQuotientMap, hinj⟩

end TopCat
