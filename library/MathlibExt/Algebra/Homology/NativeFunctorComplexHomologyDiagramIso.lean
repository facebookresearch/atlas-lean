/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyCriteria

/-!
# Natural original homology diagrams of assembled complexes

The component comparison is the inverse of the native exact
evaluation comparison of the original short-complex homology.
Native mapNatTrans and comparison naturality earn its actual
naturality in both diagram objects and original family maps.
No pointwise or global comparison isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}

/-- Native exact evaluation earns the actual original homology diagram comparison. -/
def ofFunctorHomologyIso (F : J ⥤ HomologicalComplex D c) (i : ι) :
    (ofFunctor F).homology i ≅ F ⋙ homologyFunctor D c i :=
  NatIso.ofComponents
    (fun j => (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).symm)
    (by
      intro j j' u
      have h := ShortComplex.homologyMap_mapNatTrans ((ofFunctor F).sc i)
        ((evaluation J D).map u)
      change ((ofFunctor F).homology i).map u ≫
          (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j')).inv =
        (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).inv ≫
          ShortComplex.homologyMap
            (((ofFunctor F).sc i).mapNatTrans ((evaluation J D).map u))
      rw [h]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])

/-- The original homology comparison component is the inverse native evaluation chart. -/
theorem ofFunctorHomologyIso_hom_app
    (F : J ⥤ HomologicalComplex D c) (i : ι) (j : J) :
    (ofFunctorHomologyIso F i).hom.app j =
      (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).inv := rfl

/-- The inverse original homology comparison uses the actual native evaluation chart. -/
theorem ofFunctorHomologyIso_inv_app
    (F : J ⥤ HomologicalComplex D c) (i : ι) (j : J) :
    (ofFunctorHomologyIso F i).inv.app j =
      (((ofFunctor F).sc i).mapHomologyIso ((evaluation J D).obj j)).hom := rfl

/--
Original assembled family maps commute with the actual natural homology
diagram comparison.
-/
theorem ofFunctorHomologyIso_hom_naturality
    {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) (i : ι) :
    homologyMap (ofFunctorMap a) i ≫ (ofFunctorHomologyIso G i).hom =
      (ofFunctorHomologyIso F i).hom ≫ whiskerRight a (homologyFunctor D c i) := by
  apply NatTrans.ext
  funext j
  simpa only [] using ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a)) ((evaluation J D).obj j)

/--
The inverse original homology diagram comparison commutes with every
actual original family map.
-/
theorem ofFunctorHomologyIso_inv_naturality
    {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) (i : ι) :
    whiskerRight a (homologyFunctor D c i) ≫ (ofFunctorHomologyIso G i).inv =
      (ofFunctorHomologyIso F i).inv ≫ homologyMap (ofFunctorMap a) i := by
  apply NatTrans.ext
  funext j
  simpa only [] using ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a)) ((evaluation J D).obj j)

/-- Native original homology diagram comparison identifies the actual family-map component. -/
theorem ofFunctorHomologyMap_app_eq
    {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) (i : ι) (j : J) :
    (homologyMap (ofFunctorMap a) i).app j =
      (ofFunctorHomologyIso F i).hom.app j ≫ homologyMap (a.app j) i ≫
        (ofFunctorHomologyIso G i).inv.app j := by
  have h := congrArg (fun b => b.app j) (ofFunctorHomologyIso_hom_naturality a i)
  apply (cancel_mono ((ofFunctorHomologyIso G i).hom.app j)).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

end HomologicalComplex
