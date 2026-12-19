/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyReadoutIso
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Original local coefficient comparisons for family homology

For each original complex in the family, retain the actual native
left-homology preservation dictionary in the selected degree.
Native mapHomologyIso then gives the family comparison and its
original naturality. It is a consequence of those structural local
dictionaries, rather than a supplied comparison isomorphism or a
global exactness assumption on the coefficient.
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

/-- Actual local native homology dictionaries earn a natural coefficient comparison of families. -/
def mappedFamilyHomologyIso :
    F ⋙ H.mapHomologicalComplex c ⋙ homologyFunctor E c i ≅
      F ⋙ homologyFunctor D c i ⋙ H :=
  NatIso.ofComponents
    (fun j => ((F.obj j).sc i).mapHomologyIso H)
    (by
      intro j j' u
      simpa only [] using ShortComplex.mapHomologyIso_hom_naturality
        ((shortComplexFunctor D c i).map (F.map u)) H)

/-- The original local family coefficient chart is the actual native homology chart. -/
theorem mappedFamilyHomologyIso_hom_app (j : J) :
    (mappedFamilyHomologyIso H F i).hom.app j =
      (((F.obj j).sc i).mapHomologyIso H).hom := rfl

/-- The inverse local family coefficient chart retains the actual original native inverse. -/
theorem mappedFamilyHomologyIso_inv_app (j : J) :
    (mappedFamilyHomologyIso H F i).inv.app j =
      (((F.obj j).sc i).mapHomologyIso H).inv := rfl

variable {F} {G : J ⥤ HomologicalComplex D c}
  [∀ j : J, H.PreservesLeftHomologyOf ((G.obj j).sc i)]

/-- Original family maps commute with the earned local coefficient homology comparison. -/
theorem mappedFamilyHomologyIso_hom_naturality (a : F ⟶ G) :
    whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i) ≫
        (mappedFamilyHomologyIso H G i).hom =
      (mappedFamilyHomologyIso H F i).hom ≫
        whiskerRight a (homologyFunctor D c i ⋙ H) := by
  apply NatTrans.ext
  funext j
  simpa only [] using ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor D c i).map (a.app j)) H

/-- Inverse local coefficient charts retain naturality of every original family map. -/
theorem mappedFamilyHomologyIso_inv_naturality (a : F ⟶ G) :
    whiskerRight a (homologyFunctor D c i ⋙ H) ≫
        (mappedFamilyHomologyIso H G i).inv =
      (mappedFamilyHomologyIso H F i).inv ≫
        whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i) := by
  apply NatTrans.ext
  funext j
  simpa only [] using ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor D c i).map (a.app j)) H

/-- Actual original coefficient-family maps are read through the earned local native charts. -/
theorem mappedFamilyHomologyMap_readout (a : F ⟶ G) :
    whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i) =
      (mappedFamilyHomologyIso H F i).hom ≫
        whiskerRight a (homologyFunctor D c i ⋙ H) ≫
          (mappedFamilyHomologyIso H G i).inv := by
  apply (cancel_mono (mappedFamilyHomologyIso H G i).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    mappedFamilyHomologyIso_hom_naturality H i a

/-- Earned local coefficient charts identify zero of the actual original family map. -/
theorem mappedFamilyHomologyMap_zero_iff (a : F ⟶ G) :
    whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i) = 0 ↔
      whiskerRight a (homologyFunctor D c i ⋙ H) = 0 := by
  rw [mappedFamilyHomologyMap_readout H i a]
  constructor
  · intro h
    have h' := congrArg
      (fun b => (mappedFamilyHomologyIso H F i).inv ≫ b ≫
        (mappedFamilyHomologyIso H G i).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.comp_zero, Category.zero_comp] using h'
  · intro h
    rw [h, Category.comp_zero, Category.zero_comp]

/-- Earned local charts identify monicity of the actual mapped original family homology. -/
theorem mappedFamilyHomologyMap_mono_iff (a : F ⟶ G) :
    Mono (whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i)) ↔
      Mono (whiskerRight a (homologyFunctor D c i ⋙ H)) := by
  rw [mappedFamilyHomologyMap_readout H i a]
  constructor
  · intro h
    letI := h
    have h' : Mono ((mappedFamilyHomologyIso H F i).inv ≫
        ((mappedFamilyHomologyIso H F i).hom ≫
          whiskerRight a (homologyFunctor D c i ⋙ H) ≫
            (mappedFamilyHomologyIso H G i).inv) ≫
        (mappedFamilyHomologyIso H G i).hom) := inferInstance
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'
  · intro h
    letI := h
    infer_instance

/-- Earned local charts identify epicity of the actual mapped original family homology. -/
theorem mappedFamilyHomologyMap_epi_iff (a : F ⟶ G) :
    Epi (whiskerRight a (H.mapHomologicalComplex c ⋙ homologyFunctor E c i)) ↔
      Epi (whiskerRight a (homologyFunctor D c i ⋙ H)) := by
  rw [mappedFamilyHomologyMap_readout H i a]
  constructor
  · intro h
    letI := h
    have h' : Epi ((mappedFamilyHomologyIso H F i).inv ≫
        ((mappedFamilyHomologyIso H F i).hom ≫
          whiskerRight a (homologyFunctor D c i ⋙ H) ≫
            (mappedFamilyHomologyIso H G i).inv) ≫
        (mappedFamilyHomologyIso H G i).hom) := inferInstance
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'
  · intro h
    letI := h
    infer_instance

end HomologicalComplex
