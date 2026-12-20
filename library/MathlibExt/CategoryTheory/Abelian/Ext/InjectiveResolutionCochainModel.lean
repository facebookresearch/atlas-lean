/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Integer cochain models of native injective resolutions

Extending a native injective resolution from natural to integer degrees gives an
original K-injective model with its quasi-isomorphic augmentation. Native descent
maps preserve those augmentations and respect identities and composition up to
homotopy. A descended map is a quasi-isomorphism exactly when the original object
map is invertible, as detected by degree-zero homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- A native injective resolution extends to a cochain complex in integer degrees. -/
abbrev injectiveResolutionCochain (I : InjectiveResolution X) : CochainComplex C ℤ :=
  I.cocomplex.extend ComplexShape.embeddingUpNat

instance injectiveResolutionCochain_isKInjective (I : InjectiveResolution X) :
    (injectiveResolutionCochain I).IsKInjective :=
  inferInstanceAs (I.cocomplex.extend ComplexShape.embeddingUpNat).IsKInjective

/-- The original resolution augmentation extends through the native single-complex isomorphism. -/
def injectiveResolutionCochainAugmentation (I : InjectiveResolution X) :
    (CochainComplex.singleFunctor C 0).obj X ⟶ injectiveResolutionCochain I :=
  (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
    HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat

instance injectiveResolutionCochainAugmentation_quasiIso (I : InjectiveResolution X) :
    QuasiIso (injectiveResolutionCochainAugmentation I) := by
  dsimp only [injectiveResolutionCochainAugmentation]
  infer_instance

/-- Native descent of an object morphism extends to the integer cochain models. -/
def injectiveResolutionCochainMap (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    injectiveResolutionCochain I ⟶ injectiveResolutionCochain J :=
  HomologicalComplex.extendMap (InjectiveResolution.desc f J I) ComplexShape.embeddingUpNat

private lemma extendSingleIso_inv_naturality (f : X ⟶ Y) :
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
        HomologicalComplex.extendMap ((CochainComplex.single₀ C).map f)
          ComplexShape.embeddingUpNat =
      (CochainComplex.singleFunctor C 0).map f ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat Y 0 0 rfl).inv := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.extendSingleIso_inv_f,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := 0) rfl,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- The integer model map commutes with the actual original resolution augmentations. -/
lemma injectiveResolutionCochainMap_augmentation (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    injectiveResolutionCochainAugmentation I ≫ injectiveResolutionCochainMap f I J =
      (CochainComplex.singleFunctor C 0).map f ≫ injectiveResolutionCochainAugmentation J := by
  calc
    _ = (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (I.ι ≫ InjectiveResolution.desc f J I)
          ComplexShape.embeddingUpNat := by
      simp only [injectiveResolutionCochainAugmentation, injectiveResolutionCochainMap,
        HomologicalComplex.extendMap_comp, Category.assoc]
    _ = (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
        HomologicalComplex.extendMap ((CochainComplex.single₀ C).map f ≫ J.ι)
          ComplexShape.embeddingUpNat := by
      rw [InjectiveResolution.desc_commutes]
    _ = ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 rfl).inv ≫
        HomologicalComplex.extendMap ((CochainComplex.single₀ C).map f)
          ComplexShape.embeddingUpNat) ≫
        HomologicalComplex.extendMap J.ι ComplexShape.embeddingUpNat := by
      simp only [HomologicalComplex.extendMap_comp, Category.assoc]
    _ = _ := by
      rw [extendSingleIso_inv_naturality]
      simp only [injectiveResolutionCochainAugmentation, Category.assoc]

/-- Native identity descent gives the identity of the integer model up to homotopy. -/
def injectiveResolutionCochainMap_id_homotopy (I : InjectiveResolution X) :
    Homotopy (injectiveResolutionCochainMap (𝟙 X) I I) (𝟙 (injectiveResolutionCochain I)) := by
  simpa only [injectiveResolutionCochainMap, HomologicalComplex.extendMap_id] using
    (InjectiveResolution.descIdHomotopy X I).extend ComplexShape.embeddingUpNat

/-- Native composition descent gives composition of the integer models up to homotopy. -/
def injectiveResolutionCochainMap_comp_homotopy (f : X ⟶ Y) (g : Y ⟶ Z)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (K : InjectiveResolution Z) :
    Homotopy (injectiveResolutionCochainMap (f ≫ g) I K)
      (injectiveResolutionCochainMap f I J ≫ injectiveResolutionCochainMap g J K) := by
  simpa only [injectiveResolutionCochainMap, HomologicalComplex.extendMap_comp] using
    (InjectiveResolution.descCompHomotopy f g I J K).extend ComplexShape.embeddingUpNat

private lemma single_map_quasiIso_iff_isIso (f : X ⟶ Y) :
    QuasiIso ((CochainComplex.singleFunctor C 0).map f) ↔ IsIso f := by
  constructor
  · intro h
    letI : QuasiIso ((CochainComplex.singleFunctor C 0).map f) := h
    haveI : IsIso (HomologicalComplex.homologyMap
      ((CochainComplex.singleFunctor C 0).map f) 0) := inferInstance
    have hf : f = (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 X).inv ≫
        HomologicalComplex.homologyMap ((CochainComplex.singleFunctor C 0).map f) 0 ≫
          (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 Y).hom := by
      symm
      rw [HomologicalComplex.singleObjHomologySelfIso_inv_naturality,
        Category.assoc, Iso.inv_hom_id, comp_id]
    rw [hf]
    infer_instance
  · intro h
    letI : IsIso f := h
    infer_instance

/-- Degree-zero homology detects exactly which original maps induce quasi-isomorphisms. -/
lemma injectiveResolutionCochainMap_quasiIso_iff (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    QuasiIso (injectiveResolutionCochainMap f I J) ↔ IsIso f := by
  calc
    _ ↔ QuasiIso (injectiveResolutionCochainAugmentation I ≫
        injectiveResolutionCochainMap f I J) :=
      (quasiIso_iff_comp_left (injectiveResolutionCochainAugmentation I)
        (injectiveResolutionCochainMap f I J)).symm
    _ ↔ QuasiIso ((CochainComplex.singleFunctor C 0).map f ≫
        injectiveResolutionCochainAugmentation J) := by
      rw [injectiveResolutionCochainMap_augmentation]
    _ ↔ QuasiIso ((CochainComplex.singleFunctor C 0).map f) :=
      quasiIso_iff_comp_right ((CochainComplex.singleFunctor C 0).map f)
        (injectiveResolutionCochainAugmentation J)
    _ ↔ IsIso f := single_map_quasiIso_iff_isIso f

instance injectiveResolutionCochainMap_quasiIso_of_isIso (f : X ⟶ Y) [IsIso f]
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    QuasiIso (injectiveResolutionCochainMap f I J) :=
  (injectiveResolutionCochainMap_quasiIso_iff f I J).2 inferInstance

end CategoryTheory.Abelian.Ext
