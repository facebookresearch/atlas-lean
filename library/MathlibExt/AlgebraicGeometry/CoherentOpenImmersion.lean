/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentRestrictionLocalization
public import MathlibExt.CategoryTheory.Abelian.ArtinReesEquivalence

/-!
# Restriction of coherent sheaves along an open immersion

For an open immersion to a Noetherian scheme, the restriction functor on sheaves of modules
satisfies the condition `MathlibExt.ArtinRees.IsArtinReesLocalization` for the coherent sheaves.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Restriction along an isomorphism of schemes is an equivalence between the categories of sheaves
of modules. -/
private def restrictEquivalence (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  .mk (restrictFunctor e.hom) (restrictFunctor e.inv)
    (restrictFunctorId.symm ≪≫ restrictFunctorCongr e.inv_hom_id.symm ≪≫
      restrictFunctorComp e.inv e.hom)
    ((restrictFunctorComp e.hom e.inv).symm ≪≫ restrictFunctorCongr e.hom_inv_id ≪≫
      restrictFunctorId)

/-- **Restriction of coherent sheaves along an open immersion.** Let `f : Y ⟶ X` be an open
immersion to a Noetherian scheme. The restriction functor along `f` satisfies the condition
`MathlibExt.ArtinRees.IsArtinReesLocalization` for the sheaves of modules on `X` and on `Y` which
are zero or finitely presented. -/
theorem isArtinReesLocalization_restrictFunctor_of_isOpenImmersion [IsNoetherian X] (f : Y ⟶ X)
    [IsOpenImmersion f] :
    MathlibExt.ArtinRees.IsArtinReesLocalization (fun F : X.Modules => ZeroOrFP F)
      (fun F : Y.Modules => ZeroOrFP F) (restrictFunctor f) := by
  let e := f.isoOpensRange
  let H := restrictEquivalence e
  have : (restrictFunctor e.hom).IsEquivalence := H.isEquivalence_functor
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion f
  refine (isArtinReesLocalization_restrictFunctor f.opensRange).of_iso_comp (restrictFunctor e.hom)
    (restrictFunctorCongr f.isoOpensRange_hom_ι.symm ≪≫ restrictFunctorComp e.hom f.opensRange.ι)
    fun V hV => ⟨V.restrict e.inv, ZeroOrFP.restrict e.inv hV, ⟨H.counitIso.app V⟩⟩

end AlgebraicGeometry.Scheme.Modules
