/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

/-!
# Inverse image of a compactly supported section

The adjunction unit takes a section vanishing near a point to a section
vanishing on the inverse image of that neighbourhood.
-/

public section

open CategoryTheory TopCat TopologicalSpace Opposite

namespace MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

open CompactSupportBetti ConstructibleComplexes

/-- Compact preimages suffice for the ordinary inverse image of rational sheaves
to preserve compact support. -/
theorem SectionSupport.of_isCompact_preimage {Z W : TopCat.{0}} (f : Z ⟶ W)
    (h : ∀ {K : Set W}, IsCompact K → IsCompact (f ⁻¹' K)) : SectionSupport f where
  compact F s := by
    let a := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f).unit.app F
    let G := (pullback ℚ f).obj F
    let z : GlobalSections G := a.hom.app (op ⊤) s.val
    change IsCompact (closure (germSupport G z))
    refine (h s.property).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_closure.preimage f.hom.continuous))
    intro x hx
    apply subset_closure
    change F.presheaf.germ ⊤ (f x) _ s.val ≠ 0
    intro he
    obtain ⟨U, hU, i, _, hi⟩ := F.presheaf.germ_eq (f x) (U := ⊤) (V := ⊤)
      (by trivial) (by trivial) s.val 0 (by rw [map_zero]; exact he)
    rw [map_zero] at hi
    have hnat := ConcreteCategory.congr_hom (a.hom.naturality i.op) s.val
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change a.hom.app _ (F.presheaf.map i.op s.val) = _ at hnat
    rw [hi, map_zero] at hnat
    let v : (Opens.map f).obj U ⟶ ⊤ := homOfLE le_top
    have hr : G.presheaf.map v.op z = 0 := hnat.symm
    have hxU : x ∈ (Opens.map f).obj U := hU
    apply hx
    change G.presheaf.germ ⊤ x _ z = 0
    rw [← G.presheaf.germ_res v x hxU, ConcreteCategory.comp_apply, hr, map_zero]

end MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality
