/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairing
public import MathlibExt.Algebra.Homology.TensorUnitor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Linear Yoneda cochains from augmentations

Over a ring, an augmentation `K → B[0]` in a preadditive linear category
with a zero object gives closed degree-zero Hom cochains after coefficient
maps `B → A`, and a cochain map from the single complex on `Hom(B,A)`.

For a monoidal category with additive tensors and the indicated tensor complex,
a chain counit and coefficient unit give a unit cochain. Its Yoneda descriptor
is the tensor-unitor composite under the coefficient action's unit law.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped ZeroObject

universe w v u

namespace HomologicalComplex

section Augmentations

variable (R : Type w) [Ring R]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [HasZeroObject C]

/-- Compose the original augmentation in degree zero with a coefficient map. -/
def linearYonedaCochainOfAugmentation
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) (e : B ⟶ A) :
    ((linearHomCochainComplexFunctor R C A).obj (op K)).X 0 :=
  ε.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom ≫ e

/-- An augmented chain map gives a closed degree-zero cochain. -/
@[simp]
theorem linearYonedaCochainOfAugmentation_d
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) (e : B ⟶ A) :
    (((linearHomCochainComplexFunctor R C A).obj (op K)).d 0 1).hom
      (linearYonedaCochainOfAugmentation R C K ε e) = 0 := by
  change K.d 1 0 ≫ ε.f 0 ≫
    (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom ≫ e = 0
  have hd : K.d 1 0 ≫ ε.f 0 = 0 := by
    simpa only [single_obj_d, comp_zero] using (ε.comm 1 0).symm
  simpa only [Category.assoc, zero_comp] using
    congrArg (fun f => f ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom ≫ e) hd

/-- The augmentation acts linearly on all coefficient maps from `B` to `A`. -/
def linearYonedaCochainOfAugmentationMap
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) :
    ModuleCat.of R (B ⟶ A) ⟶
      ((linearHomCochainComplexFunctor R C A).obj (op K)).X 0 :=
  ModuleCat.ofHom (Linear.leftComp R A
    (ε.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom))

/-- A coefficient map is sent to its original augmentation cochain. -/
@[simp]
theorem linearYonedaCochainOfAugmentationMap_apply
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) (e : B ⟶ A) :
    (linearYonedaCochainOfAugmentationMap R C K ε).hom e =
      linearYonedaCochainOfAugmentation R C K ε e := by
  change (ε.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom) ≫ e =
    ε.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom ≫ e
  exact Category.assoc _ _ _

/-- The full coefficient-map morphism has closed image. -/
theorem linearYonedaCochainOfAugmentationMap_comp_d
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) :
    linearYonedaCochainOfAugmentationMap R C K ε ≫
      ((linearHomCochainComplexFunctor R C A).obj (op K)).d 0 1 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro e
  change (((linearHomCochainComplexFunctor R C A).obj (op K)).d 0 1).hom
    ((linearYonedaCochainOfAugmentationMap R C K ε).hom e) = 0
  rw [linearYonedaCochainOfAugmentationMap_apply]
  exact linearYonedaCochainOfAugmentation_d R C K ε e

/-- The native single-cochain constructor extends augmentation precomposition to a cochain map. -/
def linearYonedaCochainMapOfAugmentation
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) :
    (CochainComplex.single₀ (ModuleCat.{v} R)).obj (ModuleCat.of R (B ⟶ A)) ⟶
      (linearHomCochainComplexFunctor R C A).obj (op K) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨linearYonedaCochainOfAugmentationMap R C K ε,
      linearYonedaCochainOfAugmentationMap_comp_d R C K ε⟩

/-- The degree-zero component is the original augmentation precomposition map. -/
@[simp]
theorem linearYonedaCochainMapOfAugmentation_f_zero
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) :
    (linearYonedaCochainMapOfAugmentation R C K (A := A) ε).f 0 =
      linearYonedaCochainOfAugmentationMap R C K (A := A) ε :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end Augmentations

section ScalarCochain

variable (R : Type v) [Ring R]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [HasZeroObject C]

/-- Send a scalar to its multiple of the original augmentation cochain. -/
def linearYonedaCochainOfAugmentationHom
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) (e : B ⟶ A) :
    ModuleCat.of R R ⟶ ((linearHomCochainComplexFunctor R C A).obj (op K)).X 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _
    (linearYonedaCochainOfAugmentation R C K ε e))

/-- The scalar morphism sends each scalar to its multiple of the augmentation cochain. -/
@[simp]
theorem linearYonedaCochainOfAugmentationHom_apply
    (K : ChainComplex C ℕ) {B A : C}
    (ε : K ⟶ (ChainComplex.single₀ C).obj B) (e : B ⟶ A) (r : R) :
    (linearYonedaCochainOfAugmentationHom R C K ε e).hom r =
      r • linearYonedaCochainOfAugmentation R C K ε e := rfl

end ScalarCochain

section MonoidalUnit

variable (R : Type w) [Ring R]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]

local instance linearYonedaCochainAugmentationTensorRightPreservesInitial (X : C) :
    PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms _

/-- A coefficient unit action identifies the original counit descriptor with the tensor unitor. -/
theorem linearYonedaPairingDescOfEq_left_unit
    {Kᵤ K : ChainComplex C ℕ} [Kᵤ.HasTensor K] {U M L : C}
    (ε : Kᵤ ⟶ tensorUnit C (ComplexShape.down ℕ))
    (e : 𝟙_ C ⟶ U) (μ : U ⊗ M ⟶ L) (a : L ⟶ M)
    (hμ : (e ▷ M) ≫ μ ≫ a = (λ_ M).hom) (q : ℕ) (φ : K.X q ⟶ M) :
    linearYonedaPairingDescOfEq C μ 0 q q (Nat.zero_add q)
      (linearYonedaCochainOfAugmentation R C Kᵤ ε e) φ ≫ a =
      (tensorHom ε (𝟙 K)).f q ≫ (leftUnitor K).hom.f q ≫ φ := by
  apply mapBifunctor.hom_ext
  intro i j h
  change i + j = q at h
  change ιTensorObj Kᵤ K i j q h ≫
    linearYonedaPairingDescOfEq (K₁ := Kᵤ) (K₂ := K) C μ 0 q q (Nat.zero_add q)
      (linearYonedaCochainOfAugmentation R C Kᵤ ε e) φ ≫ a = _
  rw [ιTensorObj_comp_linearYonedaPairingDescOfEq_assoc]
  change _ = ιTensorObj Kᵤ K i j q h ≫
    (tensorHom ε (𝟙 K)).f q ≫ (leftUnitor K).hom.f q ≫ φ
  rw [ι_mapBifunctorMap_assoc]
  by_cases hi : i = 0
  · subst i
    have hj : j = q := by simpa using h
    subst j
    rw [show h = Nat.zero_add q from Subsingleton.elim _ _]
    simp only [dite_eq_left, curriedTensor_obj_obj, curriedTensor_map_app,
      id_f, curriedTensor_obj_map, whiskerLeft_id, Category.id_comp]
    rw [ιTensorObj_leftUnitor_hom_assoc]
    rw [linearYonedaCochainOfAugmentation, MonoidalCategory.tensorHom_def_assoc,
      MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.whisker_exchange_assoc]
    simp only [Category.assoc]
    rw [hμ]
    slice_lhs 3 4 => rw [MonoidalCategory.leftUnitor_naturality]
  · simp only [dite_eq_right hi]
    have hε : ε.f i = 0 := by
      apply (isZero_single_obj_X (ComplexShape.down ℕ) 0 (𝟙_ C) i hi).eq_of_tgt
    rw [hε, Functor.map_zero]
    simp

end MonoidalUnit

end HomologicalComplex
