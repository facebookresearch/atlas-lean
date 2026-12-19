/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NatInjectiveResolutionModelMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.ZMod.Basic

/-!
# Reduction modulo six on actual Nat product-total models

Given native injective resolutions of ℤ and ℤ/6, the native descent of reduction
induces the actual product-model map. The degree-zero classes are the original
augmentation classes, read using the native single-complex homology computation.
Class six is nonzero before reduction and is killed; class one maps to class one.
Postcomposition with the native descent of multiplication by three sends class
one to the nonzero class three and kills the nonzero class two. The reduction
map on H₀ is surjective and nonmonic. No scalar-extension or flatness input is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

namespace MathlibExtTest.NatProductModelModSix

abbrev C := ModuleCat.{0} ℤ

/-- The original augmentation class, using the native singleton H₀ coordinate. -/
abbrev modelClassMap {X : C} (I : InjectiveResolution X) :
    X ⟶ (natOppositeTotal I.natProductModelBicomplex).homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).inv ≫
    HomologicalComplex.homologyMap I.natProductModelAugmentation 0

theorem modelClassMap_isIso {X : C} (I : InjectiveResolution X) :
    IsIso (modelClassMap I) := by
  letI : QuasiIso I.natProductModelAugmentation := I.quasiIso_natProductModelAugmentation
  letI : IsIso (HomologicalComplex.homologyMap I.natProductModelAugmentation 0) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
      I.natProductModelAugmentation 0).1 inferInstance
  dsimp only [modelClassMap]
  infer_instance

/-- The native quasi-isomorphism inverse and singleton reader recover the input. -/
theorem modelClass_native_readback {X : C} (I : InjectiveResolution X) (x : X) :
    letI : QuasiIso I.natProductModelAugmentation := I.quasiIso_natProductModelAugmentation
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).hom
      ((HomologicalComplex.isoOfQuasiIsoAt I.natProductModelAugmentation 0).inv
        (modelClassMap I x)) = x := by
  letI : QuasiIso I.natProductModelAugmentation := I.quasiIso_natProductModelAugmentation
  let e := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X
  let q := HomologicalComplex.isoOfQuasiIsoAt I.natProductModelAugmentation 0
  have hq : q.inv (HomologicalComplex.homologyMap I.natProductModelAugmentation 0
      (e.inv x)) = e.inv x := by
    change (HomologicalComplex.homologyMap I.natProductModelAugmentation 0 ≫
      q.inv) (e.inv x) = e.inv x
    rw [HomologicalComplex.isoOfQuasiIsoAt_hom_inv_id, ModuleCat.id_apply]
  change e.hom (q.inv ((e.inv ≫
    HomologicalComplex.homologyMap I.natProductModelAugmentation 0) x)) = x
  calc
    _ = e.hom (q.inv (HomologicalComplex.homologyMap
        I.natProductModelAugmentation 0 (e.inv x))) := by rw [ModuleCat.comp_apply]
    _ = e.hom (e.inv x) := by rw [hq]
    _ = x := by
      change (e.inv ≫ e.hom) x = x
      rw [Iso.inv_hom_id, ModuleCat.id_apply]

theorem modelClassMap_naturality {X Y : C} (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (f : X ⟶ Y) (r : InjectiveResolution.Hom I J f) :
    modelClassMap I ≫ HomologicalComplex.homologyMap (I.natProductModelMap J r.hom) 0 =
      f ≫ modelClassMap J := by
  have h := congrArg (fun a : (CochainComplex.single₀ C).obj X ⟶
      natOppositeTotal J.natProductModelBicomplex => HomologicalComplex.homologyMap a 0)
    (I.natProductModelAugmentation_naturality J r)
  have hmap : HomologicalComplex.homologyMap I.natProductModelAugmentation 0 ≫
      HomologicalComplex.homologyMap (I.natProductModelMap J r.hom) 0 =
      HomologicalComplex.homologyMap ((CochainComplex.single₀ C).map f) 0 ≫
        HomologicalComplex.homologyMap J.natProductModelAugmentation 0 := by
    simpa only [HomologicalComplex.homologyMap_comp] using h
  dsimp only [modelClassMap]
  calc
    _ = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).inv ≫
        (HomologicalComplex.homologyMap I.natProductModelAugmentation 0 ≫
          HomologicalComplex.homologyMap (I.natProductModelMap J r.hom) 0) :=
      Category.assoc _ _ _
    _ = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).inv ≫
        (HomologicalComplex.homologyMap ((CochainComplex.single₀ C).map f) 0 ≫
          HomologicalComplex.homologyMap J.natProductModelAugmentation 0) := by rw [hmap]
    _ = ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 X).inv ≫
        HomologicalComplex.homologyMap ((CochainComplex.single₀ C).map f) 0) ≫
          HomologicalComplex.homologyMap J.natProductModelAugmentation 0 :=
      (Category.assoc _ _ _).symm
    _ = (f ≫ (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 Y).inv) ≫
        HomologicalComplex.homologyMap J.natProductModelAugmentation 0 := by
      rw [HomologicalComplex.singleObjHomologySelfIso_inv_naturality]
    _ = _ := Category.assoc _ _ _

theorem modelClassMap_naturality_apply {X Y : C} (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (f : X ⟶ Y) (r : InjectiveResolution.Hom I J f) (x : X) :
    HomologicalComplex.homologyMap (I.natProductModelMap J r.hom) 0 (modelClassMap I x) =
      modelClassMap J (f x) := by
  simpa only [ModuleCat.comp_apply] using
    congrArg (fun a : X ⟶ (natOppositeTotal J.natProductModelBicomplex).homology 0 => a x)
      (modelClassMap_naturality I J f r)

theorem modelClass_ne_zero {X : C} (I : InjectiveResolution X) (x : X) (hx : x ≠ 0) :
    modelClassMap I x ≠ 0 := by
  letI : IsIso (modelClassMap I) := modelClassMap_isIso I
  have hi : Function.Injective (modelClassMap I) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro h
  apply hx
  apply hi
  simpa only [(modelClassMap I).hom.map_zero] using h

abbrev integerObject : C := ModuleCat.of ℤ ℤ
abbrev residueObject : C := ModuleCat.of ℤ (ZMod 6)

/-- Reduction is the native integer cast, regarded as an integer-linear morphism. -/
abbrev reduction : integerObject ⟶ residueObject :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 6)).toIntLinearMap

@[simp] theorem reduction_apply (n : ℤ) : reduction n = (n : ZMod 6) := rfl

/-- Multiplication by three on the actual residue module. -/
abbrev triple : residueObject ⟶ residueObject :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ZMod 6 →ₗ[ℤ] ZMod 6))

@[simp] theorem triple_apply (n : ZMod 6) : triple n = (3 : ℤ) • n := rfl

theorem reduction_six : reduction 6 = 0 := by decide
theorem reduction_one : reduction 1 = 1 := by decide
theorem reduction_two : reduction 2 = 2 := by decide
theorem triple_one : triple 1 = 3 := by decide
theorem triple_two : triple 2 = 0 := by decide

variable (I : InjectiveResolution integerObject) (J : InjectiveResolution residueObject)

/-- The given resolutions and the native descent supply the reduction morphism. -/
def reductionHom : InjectiveResolution.Hom I J reduction where
  hom := InjectiveResolution.desc reduction J I
  ι_f_zero_comp_hom_f_zero :=
    HomologicalComplex.congr_hom (InjectiveResolution.desc_commutes reduction J I) 0

/-- The same native descent supplies the residue endomorphism. -/
def tripleHom : InjectiveResolution.Hom J J triple where
  hom := InjectiveResolution.desc triple J J
  ι_f_zero_comp_hom_f_zero :=
    HomologicalComplex.congr_hom (InjectiveResolution.desc_commutes triple J J) 0

abbrev reductionModelMap := I.natProductModelMap J (reductionHom I J).hom
abbrev tripleModelMap := J.natProductModelMap J (tripleHom J).hom
abbrev combinedModelMap := reductionModelMap I J ≫ tripleModelMap J

theorem combinedModelMap_native_composition :
    combinedModelMap I J = I.natProductModelMap J
      ((reductionHom I J).hom ≫ (tripleHom J).hom) := by
  exact (I.natProductModelMap_comp J J (reductionHom I J).hom (tripleHom J).hom).symm

theorem reduction_class (n : ℤ) :
    HomologicalComplex.homologyMap (reductionModelMap I J) 0 (modelClassMap I n) =
      modelClassMap J (reduction n) :=
  modelClassMap_naturality_apply I J reduction (reductionHom I J) n

theorem triple_class (n : ZMod 6) :
    HomologicalComplex.homologyMap (tripleModelMap J) 0 (modelClassMap J n) =
      modelClassMap J (triple n) :=
  modelClassMap_naturality_apply J J triple (tripleHom J) n

theorem combined_class (n : ℤ) :
    HomologicalComplex.homologyMap (combinedModelMap I J) 0 (modelClassMap I n) =
      modelClassMap J (triple (reduction n)) := by
  dsimp only [combinedModelMap]
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply,
    reduction_class, triple_class]

theorem source_class_six_ne_zero : modelClassMap I 6 ≠ 0 :=
  modelClass_ne_zero I 6 (by decide)

theorem source_class_two_ne_zero : modelClassMap I 2 ≠ 0 :=
  modelClass_ne_zero I 2 (by decide)

theorem target_class_one_ne_zero : modelClassMap J 1 ≠ 0 :=
  modelClass_ne_zero J 1 (by decide)

theorem target_class_three_ne_zero : modelClassMap J 3 ≠ 0 :=
  modelClass_ne_zero J 3 (by decide)

theorem reduction_kills_original_six :
    HomologicalComplex.homologyMap (reductionModelMap I J) 0 (modelClassMap I 6) = 0 := by
  rw [reduction_class, reduction_six, (modelClassMap J).hom.map_zero]

theorem reduction_original_one :
    HomologicalComplex.homologyMap (reductionModelMap I J) 0 (modelClassMap I 1) =
      modelClassMap J 1 := by
  rw [reduction_class, reduction_one]

theorem combined_original_one :
    HomologicalComplex.homologyMap (combinedModelMap I J) 0 (modelClassMap I 1) =
      modelClassMap J 3 := by
  rw [combined_class, reduction_one, triple_one]

theorem combined_kills_original_two :
    HomologicalComplex.homologyMap (combinedModelMap I J) 0 (modelClassMap I 2) = 0 := by
  rw [combined_class, reduction_two, triple_two, (modelClassMap J).hom.map_zero]

theorem reduction_homology_surjective :
    Function.Surjective (HomologicalComplex.homologyMap (reductionModelMap I J) 0) := by
  letI : IsIso (modelClassMap J) := modelClassMap_isIso J
  have hs : Function.Surjective (modelClassMap J) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  intro y
  obtain ⟨a, ha⟩ := hs y
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 6) a
  refine ⟨modelClassMap I n, ?_⟩
  rw [reduction_class, reduction_apply, hn, ha]

theorem reduction_homology_epi :
    Epi (HomologicalComplex.homologyMap (reductionModelMap I J) 0) :=
  (ModuleCat.epi_iff_surjective _).2 (reduction_homology_surjective I J)

theorem reduction_homology_not_mono :
    ¬ Mono (HomologicalComplex.homologyMap (reductionModelMap I J) 0) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  apply source_class_six_ne_zero I
  apply hi
  rw [reduction_kills_original_six,
    (HomologicalComplex.homologyMap (reductionModelMap I J) 0).hom.map_zero]

theorem combined_homology_not_mono :
    ¬ Mono (HomologicalComplex.homologyMap (combinedModelMap I J) 0) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).1 h
  apply source_class_two_ne_zero I
  apply hi
  rw [combined_kills_original_two,
    (HomologicalComplex.homologyMap (combinedModelMap I J) 0).hom.map_zero]

theorem combined_homology_ne_zero :
    HomologicalComplex.homologyMap (combinedModelMap I J) 0 ≠ 0 := by
  intro h
  have hz : HomologicalComplex.homologyMap (combinedModelMap I J) 0
      (modelClassMap I 1) = 0 := by rw [h]
  rw [combined_original_one] at hz
  exact target_class_three_ne_zero J hz

theorem reduction_not_quasiIso : ¬ QuasiIso (reductionModelMap I J) := by
  intro h
  letI : QuasiIso (reductionModelMap I J) := h
  letI : IsIso (HomologicalComplex.homologyMap (reductionModelMap I J) 0) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
      (reductionModelMap I J) 0).1 inferInstance
  exact reduction_homology_not_mono I J inferInstance

theorem combined_not_quasiIso : ¬ QuasiIso (combinedModelMap I J) := by
  intro h
  letI : QuasiIso (combinedModelMap I J) := h
  letI : IsIso (HomologicalComplex.homologyMap (combinedModelMap I J) 0) :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
      (combinedModelMap I J) 0).1 inferInstance
  exact combined_homology_not_mono I J inferInstance

end MathlibExtTest.NatProductModelModSix

end
