/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.CategoryTheory.Monoidal.PrimitiveComon
import MathlibExt.Algebra.Homology.TwistingAugmentationKernel
import MathlibExt.Algebra.Homology.TwistingAugmentationKernelLaws
import MathlibExt.Algebra.Homology.TwistingAugmentationKernelNaturality
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.NormNum

/-!
# A primitive integer cochain with two augmentations

The primitive coalgebra is I ⊞ ℤ with ℤ in degree −1, using the published unit-biproduct
construction. The native product of two unit monoids gives the coefficient algebra ℤ×ℤ in degree
zero. The raw degree-one cochain sends the primitive input to (0,1). Its coaugmentation and
first-augmentation composites vanish, and its Maurer–Cartan equation follows from the actual degree
support. The algebra swap sends that value to (1,0).

The coefficient (0,1) is nonzero and idempotent. Its native kernel lift retains the same
input and coefficient product. The generic raw-cochain lift preserves coaugmentation
and the Maurer–Cartan equation; the genuine augmentation square transports curvature.
The two wrong projections, original and transported nonzero inputs, and all native
kernel characteristics are checked directly with the original integer readout.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex

namespace MathlibExtTest.ReducedMaurerCartanTwoAugmentations

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev Z : M := ModuleCat.of ℤ ℤ

local instance gradedTensor : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance tensorLeftEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance tensorRightEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance tensor12 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance tensor23 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance tensor4 : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private lemma tensor_add_left_canonical {K L P Q : H}
    (f g : K ⟶ L) (h : P ⟶ Q) :
    HomologicalComplex.tensorHom (f + g) h =
      HomologicalComplex.tensorHom f h + HomologicalComplex.tensorHom g h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_left (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)
private lemma tensor_add_right_canonical {K L P Q : H}
    (f : K ⟶ L) (g h : P ⟶ Q) :
    HomologicalComplex.tensorHom f (g + h) =
      HomologicalComplex.tensorHom f g + HomologicalComplex.tensorHom f h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_right (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)

local instance cochainMonoidalPreadditive : MonoidalPreadditive H := by
  letI : MonoidalPreadditive H := CochainComplex.moduleCochainMonoidalPreadditive (R := ℤ)
  refine
    { whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero
      zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight
      whiskerLeft_add := ?_
      add_whiskerRight := ?_ }
  · intro X Y Z f g
    change HomologicalComplex.tensorHom (𝟙 X) (f + g) =
      HomologicalComplex.tensorHom (𝟙 X) f + HomologicalComplex.tensorHom (𝟙 X) g
    exact tensor_add_right_canonical (𝟙 X) f g
  · intro X Y Z f g
    change HomologicalComplex.tensorHom (f + g) (𝟙 X) =
      HomologicalComplex.tensorHom f (𝟙 X) + HomologicalComplex.tensorHom g (𝟙 X)
    exact tensor_add_left_canonical f g (𝟙 X)


private abbrev U : H := (HomologicalComplex.single M (ComplexShape.up ℤ) (-1)).obj Z
private abbrev C : H := I ⊞ U
private abbrev counit : C ⟶ I := ComonObj.primitiveCounit U
private abbrev comul : C ⟶ C ⊗ C := ComonObj.primitiveComul U
local instance primitiveComonoid : ComonObj C := ComonObj.primitive U

private def unitProduct (D : Type*) [Category D] [MonoidalCategory D]
    [HasBinaryProduct (𝟙_ D) (𝟙_ D)] :
    LimitCone (pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))) :=
  let F := pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))
  let c₀ : BinaryFan (𝟙_ D) (𝟙_ D) :=
    BinaryFan.mk (prod.fst : (𝟙_ D) ⨯ (𝟙_ D) ⟶ 𝟙_ D) prod.snd
  let e := pairComp (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D)) (Mon.forget D)
  let c : Cone (F ⋙ Mon.forget D) := (Cone.postcompose e.inv).obj c₀
  let hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv e c₀).symm (prodIsProd (𝟙_ D) (𝟙_ D))
  ⟨Mon.limitCone F c hc, Mon.limitConeIsLimit F c hc⟩

private abbrev algebra : Mon H := (unitProduct H).cone.pt
private abbrev A : H := algebra.X
local instance coefficientMonoid : MonObj A := algebra.mon
private abbrev p₀Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.left⟩
private abbrev p₁Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.right⟩
private abbrev p₀ : A ⟶ I := p₀Mon.hom
private abbrev p₁ : A ⟶ I := p₁Mon.hom
local instance firstAugmentationMonoid : IsMonHom p₀ := p₀Mon.isMonHom_hom
local instance secondAugmentationMonoid : IsMonHom p₁ := p₁Mon.isMonHom_hom

private lemma p₀_eq_fst : p₀ = (prod.fst : A ⟶ I) := by
  simp [p₀, p₀Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]
  change (prod.fst : A ⟶ I) ≫ 𝟙 I = prod.fst
  exact Category.comp_id (prod.fst : A ⟶ I)

private lemma p₁_eq_snd : p₁ = (prod.snd : A ⟶ I) := by
  simp [p₁, p₁Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]
  change (prod.snd : A ⟶ I) ≫ 𝟙 I = prod.snd
  exact Category.comp_id (prod.snd : A ⟶ I)

private def second : I ⟶ A := prod.lift 0 (𝟙 I)
private lemma second_first : second ≫ p₀ = 0 := by
  rw [p₀_eq_fst]
  exact prod.lift_fst _ _
private lemma second_second : second ≫ p₁ = 𝟙 I := by
  rw [p₁_eq_snd]
  exact prod.lift_snd _ _

private def swapMon : algebra ⟶ algebra :=
  (unitProduct H).isLimit.lift (BinaryFan.mk p₁Mon p₀Mon)
private abbrev swap : A ⟶ A := swapMon.hom
local instance swapMonoid : IsMonHom swap := swapMon.isMonHom_hom
private lemma swap_first : swap ≫ p₀ = p₁ := by
  have h : swapMon ≫ p₀Mon = p₁Mon :=
    (unitProduct H).isLimit.fac (BinaryFan.mk p₁Mon p₀Mon) ⟨WalkingPair.left⟩
  exact congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) h
private lemma swap_second : swap ≫ p₁ = p₀ := by
  have h : swapMon ≫ p₁Mon = p₀Mon :=
    (unitProduct H).isLimit.fac (BinaryFan.mk p₁Mon p₀Mon) ⟨WalkingPair.right⟩
  exact congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) h

private abbrev η : I ⟶ C := biprod.inl
private abbrev unitCoordinate : I.X 0 ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) 0 Z
private abbrev primitiveCoordinate : U.X (-1) ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) (-1) Z
private abbrev unitTau : HomComplex.Cochain C I 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    ((biprod.snd : C ⟶ U).f (-1) ≫ primitiveCoordinate.hom ≫ unitCoordinate.inv) 1
private abbrev τ : HomComplex.Cochain C A 1 :=
  unitTau.comp (HomComplex.Cochain.ofHom second) (add_zero 1)

private lemma coefficient_isZero (q : ℤ) (hq : q ≠ 0) : IsZero (A.X q) := by
  have hI : IsZero (I.X q) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) q hq
  have hprod : IsZero (I.X q ⨯ I.X q) := by
    rw [IsZero.iff_id_eq_zero]
    apply prod.hom_ext <;> exact hI.eq_of_tgt _ _
  exact hprod.of_iso (PreservesLimitPair.iso (eval M (ComplexShape.up ℤ) q) I I)

private lemma degreeTwo_zero (f : HomComplex.Cochain C A 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hq : q = 0
  · rcases hq with rfl
    have hp0 : p ≠ 0 := by intro h; subst p; norm_num at hpq
    have hpm : p ≠ -1 := by intro h; subst p; norm_num at hpq
    have hI : IsZero (I.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) p hp0
    have hU : IsZero (U.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z p hpm
    have hC : IsZero (C.X p) := by
      rw [IsZero.iff_id_eq_zero]
      have htotal : 𝟙 (C.X p) =
          (biprod.fst : C ⟶ I).f p ≫ (biprod.inl : I ⟶ C).f p +
            (biprod.snd : C ⟶ U).f p ≫ (biprod.inr : U ⟶ C).f p := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
          HomologicalComplex.id_f] using HomologicalComplex.congr_hom
            (biprod.total : (biprod.fst : C ⟶ I) ≫ (biprod.inl : I ⟶ C) +
              (biprod.snd : C ⟶ U) ≫ (biprod.inr : U ⟶ C) = 𝟙 C).symm p
      have hf : (biprod.fst : C ⟶ I).f p = 0 := hI.eq_of_tgt _ _
      have hg : (biprod.snd : C ⟶ U).f p = 0 := hU.eq_of_tgt _ _
      simpa only [hf, hg, zero_comp, zero_add] using htotal
    exact hC.eq_of_src _ _
  · exact (coefficient_isZero q hq).eq_of_tgt _ _

private lemma τ_isMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0 :=
  degreeTwo_zero _

private lemma unitTau_coaugmentation :
    (HomComplex.Cochain.ofHom η).comp unitTau (zero_add 1) = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  simp only [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.zero_v]
  let component : C.X (-1) ⟶ I.X 0 :=
    (biprod.snd : C ⟶ U).f (-1) ≫ primitiveCoordinate.hom ≫ unitCoordinate.inv
  by_cases hp : p = -1
  · subst p
    have hq : q = 0 := by lia
    subst hq
    have hread : unitTau.v (-1) 0 (by decide) = component :=
      HomComplex.Cochain.single_v component 1 (by decide)
    have hzero : η.f (-1) ≫ (biprod.snd : C ⟶ U).f (-1) = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom (biprod.inl_snd : η ≫ (biprod.snd : C ⟶ U) = 0) (-1)
    change η.f (-1) ≫ unitTau.v (-1) 0 (by decide) = 0
    rw [hread]
    simp only [component, ← Category.assoc, hzero, zero_comp]
  · have hread : unitTau.v p q hpq = 0 :=
      HomComplex.Cochain.single_v_eq_zero component 1 p q hpq hp
    rw [hread, comp_zero]

private lemma τ_first : τ.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = 0 := by
  rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, second_first, HomComplex.Cochain.ofHom_zero,
    HomComplex.Cochain.comp_zero]
private lemma τ_second :
    τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = unitTau := by
  rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, second_second, HomComplex.Cochain.comp_id]

private lemma τ_coaugmentation :
    (HomComplex.Cochain.ofHom η).comp τ (zero_add 1) = 0 := by
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain
      (HomComplex.Cochain.ofHom η) unitTau,
    unitTau_coaugmentation, HomComplex.Cochain.zero_comp]

private abbrev primitiveInput : C.X (-1) :=
  ((biprod.inr : U ⟶ C).f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ))
private def unitProbe (f : HomComplex.Cochain C I 1) : ℤ :=
  unitCoordinate.hom.hom ((f.v (-1) 0 (by decide)).hom primitiveInput)
private def probe (p : A ⟶ I) (f : HomComplex.Cochain C A 1) : ℤ :=
  unitProbe (f.comp (HomComplex.Cochain.ofHom p) (add_zero 1))
private lemma unitProbe_zero : unitProbe 0 = 0 := by simp [unitProbe]

private lemma unitProbe_tau : unitProbe unitTau = 1 := by
  have hprojection : (biprod.inr : U ⟶ C).f (-1) ≫ (biprod.snd : C ⟶ U).f (-1) =
      𝟙 (U.X (-1)) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (biprod.inr_snd : (biprod.inr : U ⟶ C) ≫ (biprod.snd : C ⟶ U) = 𝟙 U) (-1)
  have hvalue : ((biprod.snd : C ⟶ U).f (-1)).hom primitiveInput =
      primitiveCoordinate.inv.hom (1 : ℤ) :=
    ConcreteCategory.congr_hom hprojection (primitiveCoordinate.inv.hom (1 : ℤ))
  change unitCoordinate.hom.hom (unitCoordinate.inv.hom
    (primitiveCoordinate.hom.hom (((biprod.snd : C ⟶ U).f (-1)).hom primitiveInput))) = 1
  rw [hvalue]
  have hu : primitiveCoordinate.hom.hom (primitiveCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ConcreteCategory.congr_hom primitiveCoordinate.inv_hom_id (1 : ℤ)
  rw [hu]
  exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)

private lemma original_first : probe p₀ τ = 0 := by
  change unitProbe (τ.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 0
  rw [τ_first, unitProbe_zero]
private lemma original_second : probe p₁ τ = 1 := by
  change unitProbe (τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 1
  rw [τ_second, unitProbe_tau]

private abbrev τSwap : HomComplex.Cochain C A 1 :=
  τ.comp (HomComplex.Cochain.ofHom swap) (add_zero 1)
private lemma τSwap_eq :
    τSwap = τ.comp (HomComplex.Cochain.ofHom swap) (add_zero 1) := rfl
private lemma τSwap_first :
    τSwap.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = unitTau := by
  rw [τSwap_eq, HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, swap_first]
  exact τ_second
private lemma τSwap_second : τSwap.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = 0 := by
  rw [τSwap_eq, HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, swap_second]
  exact τ_first
private lemma mapped_first : probe p₀ τSwap = 1 := by
  change unitProbe (τSwap.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 1
  rw [τSwap_first, unitProbe_tau]
private lemma mapped_second : probe p₁ τSwap = 0 := by
  change unitProbe (τSwap.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 0
  rw [τSwap_second, unitProbe_zero]

/-!
## The original reduced twist in its actual augmentation kernel

The public kernel lift factors the original degree-one cochain through kernel p₀. A separate
native kernel.lift of the coefficient map (0,1) gives the same cochain on the original primitive
input. The inherited multiplication has a nonzero square on this coefficient, although the
primitive degree-one cochain has its proved Maurer–Cartan equation.
-/

private abbrev coefficientKernel : H := kernel p₀
private abbrev kernelInclusion : coefficientKernel ⟶ A := kernel.ι p₀
private def kernelSecond : I ⟶ coefficientKernel := kernel.lift p₀ second second_first
private lemma kernelSecond_ι : kernelSecond ≫ kernelInclusion = second := kernel.lift_ι _ _ _
private abbrev kernelTau : HomComplex.Cochain C coefficientKernel 1 :=
  HomComplex.Cochain.liftKernel p₀ τ τ_first
private lemma kernelTau_ι :
    kernelTau.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1) = τ :=
  HomComplex.Cochain.liftKernel_comp_ι p₀ τ τ_first

private lemma kernelTau_coefficient :
    kernelTau = unitTau.comp (HomComplex.Cochain.ofHom kernelSecond) (add_zero 1) := by
  apply HomComplex.Cochain.comp_ofHom_kernel_injective p₀
  dsimp only
  rw [HomComplex.Cochain.liftKernel_comp_ι,
    HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, kernelSecond_ι]

private def kernelProbe (f : HomComplex.Cochain C coefficientKernel 1) : ℤ :=
  probe p₁ (f.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1))
private lemma kernelTau_read : kernelProbe kernelTau = 1 := by
  change probe p₁ (kernelTau.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1)) = 1
  rw [kernelTau_ι]
  exact original_second
private lemma kernelTau_ne_zero : kernelTau ≠ 0 := by
  intro h
  have hv := kernelTau_read
  change unitProbe ((kernelTau.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1)).comp
    (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 1 at hv
  rw [h, HomComplex.Cochain.zero_comp, HomComplex.Cochain.zero_comp, unitProbe_zero] at hv
  norm_num at hv

private lemma second_multiplication :
    (second ⊗ₘ second) ≫ MonObj.mul (X := A) = (λ_ I).hom ≫ second := by
  let f : I ⊗ I ⟶ A := (second ⊗ₘ second) ≫ MonObj.mul (X := A)
  let g : I ⊗ I ⟶ A := (λ_ I).hom ≫ second
  have h₀ : f ≫ p₀ = g ≫ p₀ := by
    change ((second ⊗ₘ second) ≫ MonObj.mul (X := A)) ≫ p₀ =
      ((λ_ I).hom ≫ second) ≫ p₀
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom p₀, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [second_first, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  have h₁ : f ≫ p₁ = g ≫ p₁ := by
    change ((second ⊗ₘ second) ≫ MonObj.mul (X := A)) ≫ p₁ =
      ((λ_ I).hom ≫ second) ≫ p₁
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom p₁, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    have hmul : MonObj.mul (X := I) = (λ_ I).hom := rfl
    simp only [second_second, MonoidalCategory.id_tensorHom,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, hmul]
  change f = g
  apply prod.hom_ext
  · exact (congrArg (fun k : A ⟶ I => f ≫ k) p₀_eq_fst.symm).trans
      (h₀.trans (congrArg (fun k : A ⟶ I => g ≫ k) p₀_eq_fst))
  · exact (congrArg (fun k : A ⟶ I => f ≫ k) p₁_eq_snd.symm).trans
      (h₁.trans (congrArg (fun k : A ⟶ I => g ≫ k) p₁_eq_snd))

private lemma kernelSecond_multiplication :
    (kernelSecond ⊗ₘ kernelSecond) ≫ CochainComplex.augmentationKernelMul p₀ =
      (λ_ I).hom ≫ kernelSecond := by
  apply (cancel_mono kernelInclusion).1
  simp only [Category.assoc, CochainComplex.augmentationKernelMul_ι, kernelSecond_ι]
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, kernelSecond_ι]
  exact second_multiplication
private lemma kernelSecond_ne_zero : kernelSecond ≠ 0 := by
  intro h
  have hk : kernelTau = 0 := by
    rw [kernelTau_coefficient, h, HomComplex.Cochain.ofHom_zero, HomComplex.Cochain.comp_zero]
  exact kernelTau_ne_zero hk

/-! The native coefficient-kernel map for the original algebra swap. These tests
retain the actual primitive input and both distinct augmentations. -/

private lemma swapKernelAugmentationSquare : p₀ ≫ 𝟙 I = swap ≫ p₁ := by
  simpa only [Category.comp_id] using swap_second.symm

private abbrev swapKernelMap : kernel p₀ ⟶ kernel p₁ :=
  kernel.map p₀ p₁ swap (𝟙 I) swapKernelAugmentationSquare

private lemma swapKernelLift_original :
    ((HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
        (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)).comp
          (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero 1) = τSwap := by
  simp only [HomComplex.Cochain.comp_kernel_map_ι, HomComplex.Cochain.liftKernel_comp_ι]

private lemma τSwap_coaugmentation :
    (HomComplex.Cochain.ofHom η).comp τSwap (zero_add 1) = 0 := by
  change (HomComplex.Cochain.ofHom η).comp
    (τ.comp (HomComplex.Cochain.ofHom swap) (add_zero 1)) (zero_add 1) = 0
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    τ_coaugmentation, HomComplex.Cochain.zero_comp]

private lemma kernelTau_isMC :
    HomComplex.δ 1 (1 + 1) kernelTau +
      CochainComplex.augmentationKernelConv p₀ kernelTau kernelTau = 0 :=
  CochainComplex.augmentationKernelLift_isMC p₀ τ τ_first τ_isMC

private abbrev kernelTauSwap : HomComplex.Cochain C (kernel p₁) 1 :=
  kernelTau.comp (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)

private lemma kernelTauSwap_isMC :
    HomComplex.δ 1 (1 + 1) kernelTauSwap +
      CochainComplex.augmentationKernelConv p₁ kernelTauSwap kernelTauSwap = 0 := by
  have h := CochainComplex.augmentationKernelCurvature_map p₀ p₁ swap
    swapKernelAugmentationSquare kernelTau
  simpa only [kernelTau_isMC, HomComplex.Cochain.zero_comp] using h

private lemma τSwap_isMC : HomComplex.δ 1 (1 + 1) τSwap + conv τSwap τSwap = 0 := by
  let mapped : HomComplex.Cochain C A 1 :=
    kernelTauSwap.comp (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero 1)
  have hδ :
      (HomComplex.δ 1 (1 + 1) kernelTauSwap).comp
        (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero (1 + 1)) =
          HomComplex.δ 1 (1 + 1) mapped :=
    (HomComplex.δ_comp_ofHom kernelTauSwap (kernel.ι p₁) (1 + 1)).symm
  have h := congrArg
    (fun z : HomComplex.Cochain C (kernel p₁) (1 + 1) =>
      z.comp (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero (1 + 1)))
    kernelTauSwap_isMC
  rw [HomComplex.Cochain.add_comp, hδ, CochainComplex.augmentationKernelConv_comp_ι,
    HomComplex.Cochain.zero_comp] at h
  change HomComplex.δ 1 (1 + 1) mapped + conv mapped mapped = 0 at h
  have hmapped : mapped = τSwap := swapKernelLift_original
  exact (congrArg (fun z : HomComplex.Cochain C A 1 => HomComplex.δ 1 (1 + 1) z + conv z z)
    hmapped).symm.trans h

/-! The original eight mathematical cases, stated on the raw cochains. -/

/-- The original primitive input has coefficient value (0,1). -/
example : probe p₀ τ = 0 ∧ probe p₁ τ = 1 := ⟨original_first, original_second⟩
/-- The actual nonzero cochain has its MC equation and both reduction composites. -/
example : (HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) ∧
    ((HomComplex.Cochain.ofHom η).comp τ (zero_add 1) = 0) ∧
    (τ.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = 0) :=
  ⟨τ_isMC, τ_coaugmentation, τ_first⟩
/-- The genuine algebra swap preserves the MC equation and the second reduction. -/
example : (HomComplex.δ 1 (1 + 1) τSwap + conv τSwap τSwap = 0) ∧
    ((HomComplex.Cochain.ofHom η).comp τSwap (zero_add 1) = 0) ∧
    (τSwap.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = 0) :=
  ⟨τSwap_isMC, τSwap_coaugmentation, τSwap_second⟩
/-- The transported primitive input has coefficient value (1,0). -/
example : probe p₀ τSwap = 1 ∧ probe p₁ τSwap = 0 := ⟨mapped_first, mapped_second⟩
/-- The first augmentation is wrong for the transported cochain, since it reads one. -/
example : ¬ (((HomComplex.Cochain.ofHom η).comp τSwap (zero_add 1) = 0) ∧
    τSwap.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1) = 0) := by
  intro h
  have hv := congrArg unitProbe h.2
  rw [τSwap_first, unitProbe_tau, unitProbe_zero] at hv
  norm_num at hv
/-- The second augmentation is wrong for the original cochain. -/
example : ¬ (((HomComplex.Cochain.ofHom η).comp τ (zero_add 1) = 0) ∧
    τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1) = 0) := by
  intro h
  have hv := congrArg unitProbe h.2
  rw [τ_second, unitProbe_tau, unitProbe_zero] at hv
  norm_num at hv
/-- The original cochain is nonzero before any transport. -/
example : τ ≠ 0 := by
  intro h
  have hv := original_second
  change unitProbe (τ.comp (HomComplex.Cochain.ofHom p₁) (add_zero 1)) = 1 at hv
  rw [h, HomComplex.Cochain.zero_comp, unitProbe_zero] at hv
  norm_num at hv
/-- The mapped cochain is nonzero before choosing an augmentation. -/
example : τSwap ≠ 0 := by
  intro h
  have hv := mapped_first
  change unitProbe (τSwap.comp (HomComplex.Cochain.ofHom p₀) (add_zero 1)) = 1 at hv
  rw [h, HomComplex.Cochain.zero_comp, unitProbe_zero] at hv
  norm_num at hv

/-- The actual kernel inclusion gives the original nonzero degree-one cochain. -/
example : kernelTau.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1) = τ :=
  kernelTau_ι
/-- The cochain lift agrees with the native lift of the original coefficient (0,1). -/
example : kernelTau = unitTau.comp (HomComplex.Cochain.ofHom kernelSecond) (add_zero 1) :=
  kernelTau_coefficient
/-- The same original primitive input still reads (0,1) through the native inclusion. -/
example : probe p₀ (kernelTau.comp (HomComplex.Cochain.ofHom kernelInclusion) (add_zero 1)) = 0 ∧
    kernelProbe kernelTau = 1 := by
  constructor
  · rw [kernelTau_ι]
    exact original_first
  · exact kernelTau_read
/-- The kernel-valued cochain is nonzero before using its Maurer–Cartan equation. -/
example : kernelTau ≠ 0 := kernelTau_ne_zero
/-- The same original coaugmentation vanishes after the kernel lift. -/
example : (HomComplex.Cochain.ofHom η).comp kernelTau (zero_add 1) = 0 :=
  CochainComplex.augmentationKernelLift_coaug p₀ η τ τ_first τ_coaugmentation
/-- The original raw MC equation gives the equation for the induced nonunital kernel convolution. -/
example : HomComplex.δ 1 (1 + 1) kernelTau +
    CochainComplex.augmentationKernelConv p₀ kernelTau kernelTau = 0 :=
  kernelTau_isMC
/-- The induced coefficient multiplication retains the square of the original (0,1). -/
example : (kernelSecond ⊗ₘ kernelSecond) ≫ CochainComplex.augmentationKernelMul p₀ =
    (λ_ I).hom ≫ kernelSecond := kernelSecond_multiplication
/-- That coefficient square is nonzero; the coefficient-kernel multiplication is not zero. -/
example : (kernelSecond ⊗ₘ kernelSecond) ≫ CochainComplex.augmentationKernelMul p₀ ≠ 0 := by
  intro h
  have hs : kernelSecond = 0 := by
    apply (cancel_epi (λ_ I).hom).1
    simpa only [comp_zero] using kernelSecond_multiplication.symm.trans h
  exact kernelSecond_ne_zero hs


/-- The actual first-kernel lift is sent to the actual second-kernel lift. -/
example :
    (HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
        (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1) =
      HomComplex.Cochain.liftKernel p₁ τSwap τSwap_second := by
  simpa only [τSwap_eq] using
    HomComplex.Cochain.liftKernel_naturality p₀ p₁ swap (𝟙 I)
      swapKernelAugmentationSquare τ τ_first

/-- Before any quotient, the transported original primitive input still reads one. -/
example : probe p₀
    (((HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
      (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)).comp
        (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero 1)) = 1 := by
  rw [swapKernelLift_original]
  exact mapped_first

/-- The actual target augmentation vanishes on that same transported input. -/
example : probe p₁
    (((HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
      (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)).comp
        (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero 1)) = 0 := by
  rw [swapKernelLift_original]
  exact mapped_second

/-- Transport does not kill the original kernel-valued primitive cochain. -/
example : (HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
    (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1) ≠ 0 := by
  intro h
  have hv : probe p₀
      (((HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
        (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)).comp
          (HomComplex.Cochain.ofHom (kernel.ι p₁)) (add_zero 1)) = 1 := by
    rw [swapKernelLift_original]
    exact mapped_first
  rw [h, HomComplex.Cochain.zero_comp] at hv
  have hz : (0 : ℤ) = 1 := by
    simpa only [probe, HomComplex.Cochain.zero_comp, unitProbe_zero] using hv
  norm_num at hz

/-- The same native coefficient map preserves vanishing on the original coaugmentation. -/
example : (HomComplex.Cochain.ofHom η).comp
    ((HomComplex.Cochain.liftKernel p₀ τ τ_first).comp
      (HomComplex.Cochain.ofHom swapKernelMap) (add_zero 1)) (zero_add 1) = 0 := by
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    CochainComplex.augmentationKernelLift_coaug p₀ η τ τ_first τ_coaugmentation,
    HomComplex.Cochain.zero_comp]

end MathlibExtTest.ReducedMaurerCartanTwoAugmentations
