/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.Embedding.ExtendHomologyFunctor
public import MathlibExt.Algebra.Homology.Embedding.SupportedRestrictionExtension

/-!
# Homology of restriction on strictly supported complexes

The existing reconstruction by zero extension and the native homology
comparison for that extension give restriction homology and its
naturality. This compares the boundary degree too.
-/

@[expose] public noncomputable section

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

universe u v w w'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {c' : ComplexShape J}
  (e : c.Embedding c') [e.IsRelIff]

/-- Restriction of a strictly supported complex preserves homology at any
degree in the embedding range. -/
def supportedRestrictionHomologyIso (K : HomologicalComplex C c')
    [K.IsStrictlySupported e] (i : I) (j : J) (h : e.f i = j) :
    K.homology j ≅ (K.restriction e).homology i :=
  (homologyFunctor C c' j).mapIso (restrictExtendIsoOfIsStrictlySupported K e).symm ≪≫
    (extendHomologyFunctorIso e i j h).app (K.restriction e)

/-- The supported restriction chart commutes with the original homology map. -/
@[reassoc]
theorem supportedRestrictionHomologyIso_hom_naturality
    {K L : HomologicalComplex C c'} [K.IsStrictlySupported e] [L.IsStrictlySupported e]
    (f : K ⟶ L) (i : I) (j : J) (h : e.f i = j) :
    homologyMap f j ≫ (supportedRestrictionHomologyIso e L i j h).hom =
      (supportedRestrictionHomologyIso e K i j h).hom ≫
        homologyMap (restrictionMap f e) i := by
  let H := homologyFunctor C c' j
  let a := restrictExtendIsoOfIsStrictlySupported K e
  let b := restrictExtendIsoOfIsStrictlySupported L e
  let η := extendHomologyFunctorIso (C := C) e i j h
  let s := η.hom.app (K.restriction e)
  let t := η.hom.app (L.restriction e)
  let f' := stupidTruncMap f e
  let g := homologyMap (restrictionMap f e) i
  have h₁ : H.map f ≫ H.map b.inv = H.map a.inv ≫ H.map f' :=
    (H.map_comp f b.inv).symm.trans
      ((congrArg (fun u => H.map u)
        (restrictExtendIsoOfIsStrictlySupported_inv_naturality e f)).trans
        (H.map_comp a.inv f'))
  have h₂ : H.map f' ≫ t = s ≫ g := η.hom.naturality (restrictionMap f e)
  change H.map f ≫ (H.map b.inv ≫ t) = (H.map a.inv ≫ s) ≫ g
  exact (Category.assoc (H.map f) (H.map b.inv) t).symm.trans
    ((congrArg (fun u => u ≫ t) h₁).trans
      ((Category.assoc (H.map a.inv) (H.map f') t).trans
        ((congrArg (fun u => H.map a.inv ≫ u) h₂).trans
          (Category.assoc (H.map a.inv) s g).symm)))

end HomologicalComplex
