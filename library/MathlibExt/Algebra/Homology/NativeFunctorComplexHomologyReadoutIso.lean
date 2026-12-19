/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyDiagramIso

/-!
# Functorial original homology readout of complex-valued diagrams

The native assembly functor followed by homology is naturally
isomorphic to native postcomposition with the degree homology functor.
The comparison is the earned original diagram comparison, and its
naturality is the original family-map equation. All degrees and diagram
universes are retained; no comparison isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}

/-- The actual native assembly homology readout is natural on all original families. -/
def functorComplexHomologyReadoutIso (i : ι) :
    functorToComplexOfFunctors ⋙ homologyFunctor (J ⥤ D) c i ≅
      (Functor.whiskeringRight J (HomologicalComplex D c) D).obj
        (homologyFunctor D c i) :=
  NatIso.ofComponents (fun F => ofFunctorHomologyIso F i)
    (fun a => ofFunctorHomologyIso_hom_naturality a i)

/--
The actual original functorial homology readout has the earned diagram comparison as component.
-/
theorem functorComplexHomologyReadoutIso_hom_app
    (i : ι) (F : J ⥤ HomologicalComplex D c) :
    (functorComplexHomologyReadoutIso (J := J) (D := D) (c := c) i).hom.app F =
      (ofFunctorHomologyIso F i).hom := rfl

/-- The actual inverse functorial readout retains the same native original component maps. -/
theorem functorComplexHomologyReadoutIso_inv_app
    (i : ι) (F : J ⥤ HomologicalComplex D c) :
    (functorComplexHomologyReadoutIso (J := J) (D := D) (c := c) i).inv.app F =
      (ofFunctorHomologyIso F i).inv := rfl

/-- The functorial original readout identifies every actual assembled family morphism. -/
theorem functorComplexHomologyReadoutIso_map
    (i : ι) {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    homologyMap (ofFunctorMap a) i =
      (ofFunctorHomologyIso F i).hom ≫ whiskerRight a (homologyFunctor D c i) ≫
        (ofFunctorHomologyIso G i).inv := by
  apply (cancel_mono (ofFunctorHomologyIso G i).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    ofFunctorHomologyIso_hom_naturality a i

/-- Zero of the original readout map is exactly zero of the pointwise native homology family map. -/
theorem ofFunctorMap_homologyMap_zero_iff_readout
    (i : ι) {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    homologyMap (ofFunctorMap a) i = 0 ↔
      whiskerRight a (homologyFunctor D c i) = 0 := by
  rw [functorComplexHomologyReadoutIso_map]
  constructor
  · intro h
    have h' := congrArg
      (fun b => (ofFunctorHomologyIso F i).inv ≫ b ≫ (ofFunctorHomologyIso G i).hom) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id, Category.comp_zero, Category.zero_comp] using h'
  · intro h
    rw [h, Category.comp_zero, Category.zero_comp]

/-- The native original readout comparison transports monicity of an assembled family map. -/
theorem ofFunctorMap_homologyMap_mono_iff_readout
    (i : ι) {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    Mono (homologyMap (ofFunctorMap a) i) ↔
      Mono (whiskerRight a (homologyFunctor D c i)) := by
  rw [functorComplexHomologyReadoutIso_map]
  constructor
  · intro h
    letI := h
    have h' : Mono ((ofFunctorHomologyIso F i).inv ≫
        ((ofFunctorHomologyIso F i).hom ≫
          whiskerRight a (homologyFunctor D c i) ≫ (ofFunctorHomologyIso G i).inv) ≫
        (ofFunctorHomologyIso G i).hom) := inferInstance
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'
  · intro h
    letI := h
    infer_instance

/-- The native original readout comparison transports epicity of the actual family map. -/
theorem ofFunctorMap_homologyMap_epi_iff_readout
    (i : ι) {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    Epi (homologyMap (ofFunctorMap a) i) ↔
      Epi (whiskerRight a (homologyFunctor D c i)) := by
  rw [functorComplexHomologyReadoutIso_map]
  constructor
  · intro h
    letI := h
    have h' : Epi ((ofFunctorHomologyIso F i).inv ≫
        ((ofFunctorHomologyIso F i).hom ≫
          whiskerRight a (homologyFunctor D c i) ≫ (ofFunctorHomologyIso G i).inv) ≫
        (ofFunctorHomologyIso G i).hom) := inferInstance
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'
  · intro h
    letI := h
    infer_instance

end HomologicalComplex
