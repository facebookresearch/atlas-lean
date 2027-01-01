/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme

private theorem residueMap_congr
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f g : A →+* B) (hf : IsLocalHom f) (hg : IsLocalHom g) (h : f = g) :
    @IsLocalRing.ResidueField.map A B _ _ _ _ f hf =
      @IsLocalRing.ResidueField.map A B _ _ _ _ g hg := by
  cases h
  rfl

/-- The actual spectrum residue map is the original local-ring residue map
through the canonical stalk identifications. -/
theorem Spec.residueFieldMap_localization_naturality
    {R S : CommRingCat.{u}} (f : R ⟶ S) (p : PrimeSpectrum S) :
    let q := PrimeSpectrum.comap f.hom p
    let l := Localization.localRingHom q.asIdeal p.asIdeal f.hom rfl
    let _ : IsLocalHom l := Localization.isLocalHom_localRingHom _ _ _ _
    (Spec.map f).residueFieldMap p ≫ (Spec.residueFieldIso S p).hom =
      (Spec.residueFieldIso R q).hom ≫ CommRingCat.ofHom (IsLocalRing.ResidueField.map l) := by
  let q := PrimeSpectrum.comap f.hom p
  let l := Localization.localRingHom q.asIdeal p.asIdeal f.hom rfl
  let _ : IsLocalHom l := Localization.isLocalHom_localRingHom _ _ _ _
  let _ : IsLocalRing ((Spec R).presheaf.stalk q) :=
    (Spec R).toLocallyRingedSpace.isLocalRing q
  let _ : IsLocalRing ((Spec S).presheaf.stalk p) :=
    (Spec S).toLocallyRingedSpace.isLocalRing p
  let eR := (Spec.stalkIso R q).commRingCatIsoToRingEquiv
  let eS := (Spec.stalkIso S p).commRingCatIsoToRingEquiv
  have h := AlgebraicGeometry.localRingHom_comp_stalkIso f p
  have hRing : (eS.symm.toRingHom.comp l).comp eR.toRingHom = ((Spec.map f).stalkMap p).hom := by
    exact congrArg CommRingCat.Hom.hom h
  let _ : IsLocalHom eR.toRingHom := IsLocalHom.of_surjective eR.toRingHom eR.surjective
  let _ : IsLocalHom eR.symm.toRingHom := IsLocalHom.of_surjective eR.symm.toRingHom eR.symm.surjective
  let _ : IsLocalHom eS.toRingHom := IsLocalHom.of_surjective eS.toRingHom eS.surjective
  let _ : IsLocalHom ((Spec.map f).stalkMap p).hom := by
    exact (Spec.map f).prop p
  apply CommRingCat.hom_ext
  change (IsLocalRing.ResidueField.map eS.toRingHom).comp
      (IsLocalRing.ResidueField.map ((Spec.map f).stalkMap p).hom) =
    (IsLocalRing.ResidueField.map l).comp (IsLocalRing.ResidueField.map eR.toRingHom)
  rw [← IsLocalRing.ResidueField.map_comp]
  have hh : eS.toRingHom.comp ((Spec.map f).stalkMap p).hom = l.comp eR.toRingHom := by
    ext a
    have hk := RingHom.congr_fun hRing a
    have hc := congrArg eS hk
    exact hc.symm.trans (eS.apply_symm_apply (l (eR a)))
  have hright : IsLocalHom (l.comp eR.toRingHom) := RingHom.isLocalHom_comp _ _
  have hleft : IsLocalHom (eS.toRingHom.comp ((Spec.map f).stalkMap p).hom) :=
    RingHom.isLocalHom_comp _ _
  exact (residueMap_congr
    (eS.toRingHom.comp ((Spec.map f).stalkMap p).hom) (l.comp eR.toRingHom) hleft hright hh).trans
      (IsLocalRing.ResidueField.map_comp eR.toRingHom l)

end AlgebraicGeometry.Scheme
