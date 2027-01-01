/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalEtalePushforwardCoherence

/-!
# Tests for the unit and composition comparisons of étale direct images

The prescribed maps on test sections leave no freedom in the comparisons. The unit comparison
undoes restriction along the first projection, and the two comparisons together make the direct
image along an isomorphism of schemes an equivalence.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence

universe u

namespace MathlibExtTest.AlgebraicGeometry.ClassicalEtalePushforwardCoherence

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} (L : EtalePullbackSystem O)
  {X Y : Scheme.{u}}

private theorem baseChangeUnit_unique (b b' : EtaleBaseChangeUnitSource X) : b = b' := by
  obtain ⟨e, he⟩ := b
  obtain ⟨e', he'⟩ := b'
  congr
  exact Iso.ext <| NatTrans.ext <| funext fun U ↦
    MorphismProperty.Over.Hom.ext ((he U).trans (he' U).symm)

private theorem module_hom_ext {M N : EtaleModules O X} {a b : M ⟶ N}
    (h : ∀ U : X.Etale, ((SheafOfModules.toSheaf (etaleStructureRing O X)).map a).hom.app (op U) =
      ((SheafOfModules.toSheaf (etaleStructureRing O X)).map b).hom.app (op U)) : a = b :=
  (SheafOfModules.toSheaf _).map_injective <|
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun U ↦ h U.unop

-- Any other choice of the comparisons is equal to this one.
example (C : EtalePushforwardCoherence L) : C = classical_etale_pushforward_coherence O L := by
  generalize classical_etale_pushforward_coherence O L = D
  obtain ⟨b, i, hi, c, hc⟩ := C
  obtain ⟨b', i', hi', c', hc'⟩ := D
  obtain rfl : b = b' := funext fun _ ↦ baseChangeUnit_unique _ _
  obtain rfl : i = i' := funext fun X ↦ Iso.ext <| NatTrans.ext <| funext fun M ↦
    module_hom_ext fun U ↦ (hi X M U).trans (hi' X M U).symm
  obtain rfl : @c = @c' := by
    funext X Y Z f g
    exact Iso.ext <| NatTrans.ext <| funext fun M ↦
      module_hom_ext fun U ↦ (hc f g M U).trans (hc' f g M U).symm
  rfl

-- Restricting a section along the first projection and then comparing gives the section back.
example (M : EtaleModules O X) (U : X.Etale) (x : M.val.obj (op U)) :
    let C := classical_etale_pushforward_coherence O L
    ((C.idIso X).hom.app M).val.app (op U)
      (M.val.presheaf.map ((C.baseId X).iso.hom.app U).op x) = x := by
  intro C
  have h := congr($(C.id_eq X M U) (M.val.presheaf.map ((C.baseId X).iso.hom.app U).op x))
  have h' := congr(M.val.presheaf.map (Quiver.Hom.op $((C.baseId X).iso.inv_hom_id_app U)) x)
  have hcomp := congr($(M.val.presheaf.map_comp ((C.baseId X).iso.hom.app U).op
    ((C.baseId X).iso.inv.app U).op) x)
  exact h.trans (hcomp.symm.trans (h'.trans congr($(M.val.presheaf.map_id (op U)) x)))

-- Direct image along an isomorphism of schemes is an equivalence.
example (e : X ≅ Y) : (etaleModulePushforward (L.ringed e.hom)).IsEquivalence := by
  let C := classical_etale_pushforward_coherence O L
  let i := (C.compIso e.hom e.inv).symm ≪≫ eqToIso (by rw [e.hom_inv_id]) ≪≫ C.idIso X
  let j := (C.compIso e.inv e.hom).symm ≪≫ eqToIso (by rw [e.inv_hom_id]) ≪≫ C.idIso Y
  exact (CategoryTheory.Equivalence.mk _ _ i.symm j).isEquivalence_functor

end MathlibExtTest.AlgebraicGeometry.ClassicalEtalePushforwardCoherence
