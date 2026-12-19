/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexLocalCoefficientReadout

/-!
# Local original dictionaries earn assembled coefficient homology charts

The original family supplies only its actual componentwise native
left-homology preservation in the selected degree. Compose the
original assembled readout, those earned local charts, and the mapped
inverse original readout. This gives the actual coefficient homology
chart without requiring a global preservation dictionary for the
postcomposition functor. Original family maps retain its naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  (H : D ⥤ E) [H.Additive] (F : J ⥤ HomologicalComplex D c) (i : ι)
  [∀ j : J, H.PreservesLeftHomologyOf ((F.obj j).sc i)]

local notation "R" => (Functor.whiskeringRight J D E).obj H

/-- Actual local original dictionaries earn the assembled coefficient homology isomorphism. -/
def ofFunctorMappedHomologyReadoutIso :
    ((R.mapHomologicalComplex c).obj (ofFunctor F)).homology i ≅
      R.obj ((ofFunctor F).homology i) :=
  ofFunctorHomologyIso (F ⋙ H.mapHomologicalComplex c) i ≪≫
    mappedFamilyHomologyIso H F i ≪≫
      R.mapIso (ofFunctorHomologyIso F i).symm

/-- The earned assembled coefficient chart uses its three actual original native factors. -/
theorem ofFunctorMappedHomologyReadoutIso_hom :
    (ofFunctorMappedHomologyReadoutIso H F i).hom =
      (ofFunctorHomologyIso (F ⋙ H.mapHomologicalComplex c) i).hom ≫
        (mappedFamilyHomologyIso H F i).hom ≫
          R.map (ofFunctorHomologyIso F i).inv := rfl

/-- The inverse earned assembled chart retains the original factors in their native order. -/
theorem ofFunctorMappedHomologyReadoutIso_inv :
    (ofFunctorMappedHomologyReadoutIso H F i).inv =
      R.map (ofFunctorHomologyIso F i).hom ≫
        (mappedFamilyHomologyIso H F i).inv ≫
          (ofFunctorHomologyIso (F ⋙ H.mapHomologicalComplex c) i).inv := rfl

variable {F} {G : J ⥤ HomologicalComplex D c}
  [∀ j : J, H.PreservesLeftHomologyOf ((G.obj j).sc i)]

/-- Original family maps commute with the assembled chart earned from actual local dictionaries. -/
theorem ofFunctorMappedHomologyReadoutIso_hom_naturality (a : F ⟶ G) :
    homologyMap ((R.mapHomologicalComplex c).map (ofFunctorMap a)) i ≫
        (ofFunctorMappedHomologyReadoutIso H G i).hom =
      (ofFunctorMappedHomologyReadoutIso H F i).hom ≫
        R.map (homologyMap (ofFunctorMap a) i) := by
  let A (X : J ⥤ HomologicalComplex D c) :=
    ofFunctorHomologyIso (X ⋙ H.mapHomologicalComplex c) i
  let B (X : J ⥤ HomologicalComplex D c)
      [∀ j : J, H.PreservesLeftHomologyOf ((X.obj j).sc i)] :=
    mappedFamilyHomologyIso H X i
  let C (X : J ⥤ HomologicalComplex D c) := R.map (ofFunctorHomologyIso X i).inv
  let f := homologyMap ((R.mapHomologicalComplex c).map (ofFunctorMap a)) i
  let g := whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i)
  let g' := whiskerRight a (homologyFunctor D c i ⋙ H)
  let h := R.map (homologyMap (ofFunctorMap a) i)
  have hA : f ≫ (A G).hom = (A F).hom ≫ g := by
    simpa only [] using ofFunctorHomologyIso_hom_naturality
      (whiskerRight a (H.mapHomologicalComplex c)) i
  have hB : g ≫ (B G).hom = (B F).hom ≫ g' :=
    mappedFamilyHomologyIso_hom_naturality H i a
  have hC : g' ≫ C G = C F ≫ h := by
    have hc := congrArg (fun b => R.map b) (ofFunctorHomologyIso_inv_naturality a i)
    simpa only [Functor.map_comp] using hc
  change f ≫ ((A G).hom ≫ (B G).hom ≫ C G) =
    ((A F).hom ≫ (B F).hom ≫ C F) ≫ h
  calc
    f ≫ ((A G).hom ≫ (B G).hom ≫ C G) =
        (f ≫ (A G).hom) ≫ (B G).hom ≫ C G := by simp only [Category.assoc]
    _ = ((A F).hom ≫ g) ≫ (B G).hom ≫ C G := by rw [hA]
    _ = (A F).hom ≫ (g ≫ (B G).hom) ≫ C G := by simp only [Category.assoc]
    _ = (A F).hom ≫ ((B F).hom ≫ g') ≫ C G := by rw [hB]
    _ = (A F).hom ≫ (B F).hom ≫ (g' ≫ C G) := by simp only [Category.assoc]
    _ = (A F).hom ≫ (B F).hom ≫ (C F ≫ h) := by rw [hC]
    _ = ((A F).hom ≫ (B F).hom ≫ C F) ≫ h := by simp only [Category.assoc]

/-- The inverse earned chart retains naturality of actual original family maps. -/
theorem ofFunctorMappedHomologyReadoutIso_inv_naturality (a : F ⟶ G) :
    R.map (homologyMap (ofFunctorMap a) i) ≫
        (ofFunctorMappedHomologyReadoutIso H G i).inv =
      (ofFunctorMappedHomologyReadoutIso H F i).inv ≫
        homologyMap ((R.mapHomologicalComplex c).map (ofFunctorMap a)) i := by
  apply (cancel_epi (ofFunctorMappedHomologyReadoutIso H F i).hom).mp
  rw [← Category.assoc, Iso.hom_inv_id_assoc]
  rw [ofFunctorMappedHomologyReadoutIso_hom_naturality H i a]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end HomologicalComplex
