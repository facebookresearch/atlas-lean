/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.BinaryTensorPower
import Mathlib.Algebra.Homology.Additive
import MathlibExt.CategoryTheory.Monoidal.TensorPowers
import MathlibExt.CategoryTheory.DGSource.CochainTensorDifferential
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
meta import Mathlib.Tactic.NormNum

/-!
# Canonical powers and an integral odd-degree tensor differential

A two-generator integer complex has generators `a,b` in each degree and the sole nonzero
differential `a ↦ b` in degree zero. The tensor of its odd-degree element with `a` has
second differential `-a ⊗ b`, detected as `-1` by the component projection. Thus the sign
is tested over `ℤ`, where replacing it by `+1` changes the detected value.

The same actual complex instantiates the canonical monoidal power functor and its natural
block splitting, including zero blocks and triple associativity. The weaker binary-power
entry point uses the original tensor coproduct hypotheses and shares the general functor engine.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
open CategoryTheory.MonoidalCategory.TensorPower

namespace MathlibExtTest.CochainTensorPowers

private abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)
private def nilpotent : V ⟶ V := ModuleCat.ofHom
  { toFun := fun z => (0, z.1)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private abbrev K : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => V) (fun i => if i = 0 then nilpotent else 0) (by
    intro i
    by_cases h : i = 0
    · subst i
      simp
    · simp [h])


namespace BinaryOnly

local instance binaryTensors : ∀ X Y : GradedObject ℤ (ModuleCat ℤ),
    GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

private abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ
private abbrev I : CochainComplex (ModuleCat ℤ) ℤ :=
  HomologicalComplex.tensorUnit (ModuleCat ℤ) (ComplexShape.up ℤ)
private abbrev P1 := (CochainComplex.binaryTensorPower (R := ℤ) 1).obj K
private abbrev unitCoordinate : I.X 0 ≅ Z :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z
private def double : K ⟶ K := (2 : ℤ) • 𝟙 K

private def componentDetector : I.X 0 ⊗ K.X 0 ⟶ Z :=
  (unitCoordinate.hom ⊗ₘ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)) ≫ (λ_ Z).hom

private def selectedDetector (p q : ℤ) : I.X p ⊗ K.X q ⟶ Z :=
  if hp : p = 0 then
    if hq : q = 0 then
      eqToHom (congrArg₂ (fun i j => I.X i ⊗ K.X j) hp hq) ≫ componentDetector
    else 0
  else 0

private def detector : P1.X 0 ⟶ Z :=
  HomologicalComplex.mapBifunctorDesc (K₁ := I) (K₂ := K)
    (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.up ℤ)
    (fun p q _ => selectedDetector p q)

private def input : P1.X 0 :=
  (HomologicalComplex.ιTensorObj I K 0 0 0 rfl).hom
    (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ))

private lemma componentDetector_value (x : ℤ × ℤ) :
    componentDetector.hom (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x) = x.1 := by
  let u : I.X 0 ⟶ Z := unitCoordinate.hom
  let v : K.X 0 ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  let l : Z ⊗ Z ⟶ Z := (λ_ Z).hom
  have ht : (u ⊗ₘ v).hom (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x) =
      u.hom (unitCoordinate.inv.hom 1) ⊗ₜ[ℤ] v.hom x :=
    ModuleCat.MonoidalCategory.tensorHom_tmul u v (unitCoordinate.inv.hom 1) x
  have hu : u.hom (unitCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ModuleCat.hom_inv_apply unitCoordinate 1
  have hv : v.hom x = x.1 := rfl
  have hp : (u ⊗ₘ v).hom (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x) =
      (1 : ℤ) ⊗ₜ[ℤ] x.1 :=
    ht.trans (congrArg₂ (fun a b : Z => a ⊗ₜ[ℤ] b) hu hv)
  have hl : l.hom ((1 : ℤ) ⊗ₜ[ℤ] x.1) = x.1 :=
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := Z) (1 : ℤ) x.1).trans
      (one_smul ℤ x.1)
  change l.hom ((u ⊗ₘ v).hom (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x)) = x.1
  exact (congrArg l.hom hp).trans hl

private lemma detector_ι : HomologicalComplex.ιTensorObj I K 0 0 0 rfl ≫ detector =
    componentDetector := by
  dsimp only [detector]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  simp [selectedDetector]

private lemma detector_point (x : ℤ × ℤ) :
    detector.hom ((HomologicalComplex.ιTensorObj I K 0 0 0 rfl).hom
      (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x)) = x.1 := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom detector_ι)
    (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x)
  change detector.hom ((HomologicalComplex.ιTensorObj I K 0 0 0 rfl).hom
    (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x)) =
      componentDetector.hom (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] x) at h
  exact h.trans (componentDetector_value x)

private lemma map_one : (CochainComplex.binaryTensorPower (R := ℤ) 1).map double =
    HomologicalComplex.tensorHom (𝟙 I) double :=
  CochainComplex.binaryTensorPower_map_succ double 0

private lemma double_value : (double.f 0).hom ((1, 0) : ℤ × ℤ) = (2, 0) := by
  change (2 : ℤ) • ((1, 0) : ℤ × ℤ) = (2, 0)
  norm_num

private lemma binary_double_value : detector.hom
    ((((CochainComplex.binaryTensorPower (R := ℤ) 1).map double).f 0).hom input) = 2 := by
  have hv :
      ((((CochainComplex.binaryTensorPower (R := ℤ) 1).map double).f 0).hom input) =
        (HomologicalComplex.ιTensorObj I K 0 0 0 rfl).hom
          (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] ((2, 0) : ℤ × ℤ)) := by
    rw [map_one]
    have h := HomologicalComplex.ι_tensorHom_apply (𝟙 I) double 0 0 0 rfl
      (unitCoordinate.inv.hom (1 : ℤ)) ((1, 0) : ℤ × ℤ)
    change ((HomologicalComplex.tensorHom (𝟙 I) double).f 0).hom input =
      (HomologicalComplex.ιTensorObj I K 0 0 0 rfl).hom
        (unitCoordinate.inv.hom 1 ⊗ₜ[ℤ] (double.f 0).hom ((1, 0) : ℤ × ℤ)) at h
    erw [double_value] at h
    exact h
  exact (congrArg detector.hom hv).trans (detector_point (2, 0))

example : detector.hom input = 1 ∧ detector.hom
    ((((CochainComplex.binaryTensorPower (R := ℤ) 1).map double).f 0).hom input) = 2 ∧
    detector.hom
      ((((CochainComplex.binaryTensorPower (R := ℤ) 1).map double).f 0).hom input) ≠ 1 := by
  refine ⟨detector_point (1, 0), binary_double_value, ?_⟩
  rw [binary_double_value]
  norm_num

end BinaryOnly

private instance (X Y Z : GradedObject ℤ (ModuleCat ℤ)) :
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intro i j
  infer_instance

private instance (X Y Z : GradedObject ℤ (ModuleCat ℤ)) :
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intro i j
  infer_instance

private abbrev a : ℤ × ℤ := (1, 0)
private abbrev b : ℤ × ℤ := (0, 1)

private def first : V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def second : V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

private def productDetector : V ⊗ V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom
    ((TensorProduct.lid ℤ ℤ).toLinearMap.comp
      (TensorProduct.map first.hom second.hom))

private def degreeTwoDetector : (K ⊗ K).X 2 ⟶ ModuleCat.of ℤ ℤ :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.up ℤ)
    (fun p q _ => if p = 1 ∧ q = 1 then productDetector else 0)

private def oddInput : (K ⊗ K).X 1 :=
  (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num)) (a ⊗ₜ[ℤ] a)

private lemma K_d_zero_one : K.d 0 1 = nilpotent := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then nilpotent else 0) 0 (0 + 1) = nilpotent
  rw [CochainComplex.of_d]
  rfl

private lemma K_d_one_two : K.d 1 2 = 0 := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then nilpotent else 0) 1 (1 + 1) = 0
  rw [CochainComplex.of_d]
  rfl

private lemma nilpotent_value : nilpotent.hom a = b := rfl

private lemma degreeTwoDetector_ι :
    HomologicalComplex.ιTensorObj K K 1 1 2 (by norm_num) ≫ degreeTwoDetector =
      productDetector := by
  dsimp only [degreeTwoDetector]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  rfl

private lemma oddDifferential :
    (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num)) ≫ (K ⊗ K).d 1 2 =
      -((𝟙 V ⊗ₘ nilpotent) ≫
        HomologicalComplex.ιTensorObj K K 1 1 2 (by norm_num)) := by
  have h := HomologicalComplex.ι_tensorObj_d K K 1 0 1 (by norm_num)
  have h12 : K.d 1 (1 + 1) = 0 := K_d_one_two
  have h01 : K.d 0 (0 + 1) = nilpotent := K_d_zero_one
  erw [h12, h01] at h
  simp only [CategoryTheory.Functor.map_zero, NatTrans.app_zero, zero_comp, zero_add,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] at h
  simpa only [Preadditive.neg_comp, MonoidalCategory.id_tensorHom] using! h

example : K.d 0 1 a = b := by
  rw [K_d_zero_one]
  exact nilpotent_value

example : K.d 0 1 a ≠ 0 := by
  rw [K_d_zero_one]
  intro h
  have hs := congrArg (fun z : ℤ × ℤ => z.2) h
  change (1 : ℤ) = 0 at hs
  exact one_ne_zero hs

example : (CochainComplex.binaryTensorPower (R := ℤ) 0).obj K =
    HomologicalComplex.tensorUnit (ModuleCat ℤ) (ComplexShape.up ℤ) := rfl

example : (CochainComplex.binaryTensorPower (R := ℤ) 2).obj K =
    HomologicalComplex.tensorObj (HomologicalComplex.tensorObj
      (HomologicalComplex.tensorUnit (ModuleCat ℤ) (ComplexShape.up ℤ)) K) K := rfl

example : tensorPowObj K 2 = (𝟙_ (CochainComplex (ModuleCat ℤ) ℤ) ⊗ K) ⊗ K := rfl

example : tensorPowMap (𝟙 K) 3 = 𝟙 (tensorPowObj K 3) := tensorPowMap_id K 3

example : (tensorPowAddIso K 2 0).hom = (ρ_ (tensorPowObj K 2)).inv :=
  tensorPowAddIso_hom_zero_right K 2

example : tensorPowMap (𝟙 K) 3 ≫ (tensorPowAddIso K 1 2).hom =
    (tensorPowAddIso K 1 2).hom ≫ (tensorPowMap (𝟙 K) 1 ⊗ₘ tensorPowMap (𝟙 K) 2) :=
  tensorPowAddIso_hom_naturality (𝟙 K) 1 2

example :
    eqToHom (congrArg (tensorPowObj K) (Nat.add_assoc 1 1 1)) ≫
        (tensorPowAddIso K 1 (1 + 1)).hom ≫
        (tensorPowObj K 1 ◁ (tensorPowAddIso K 1 1).hom) =
      (tensorPowAddIso K (1 + 1) 1).hom ≫
        ((tensorPowAddIso K 1 1).hom ▷ tensorPowObj K 1) ≫ (α_ _ _ _).hom :=
  tensorPowAddIso_hom_assoc K 1 1 1

private lemma pure_product :
    productDetector.hom ((𝟙 V ⊗ₘ nilpotent).hom (a ⊗ₜ[ℤ] a)) = 1 := by
  have hn := ModuleCat.MonoidalCategory.whiskerLeft_apply V nilpotent a a
  change (V ◁ nilpotent).hom (a ⊗ₜ[ℤ] a) = a ⊗ₜ[ℤ] nilpotent.hom a at hn
  erw [nilpotent_value] at hn
  have hw : (𝟙 V ⊗ₘ nilpotent).hom (a ⊗ₜ[ℤ] a) = a ⊗ₜ[ℤ] b := by
    simpa only [MonoidalCategory.id_tensorHom] using! hn
  erw [hw]
  change (TensorProduct.lid ℤ ℤ)
    (TensorProduct.map (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
      ((1, 0) ⊗ₜ[ℤ] (0, 1))) = (1 : ℤ)
  have hm := TensorProduct.map_tmul
    (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) (1, 0) (0, 1)
  erw [hm]
  change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simpa only [smul_eq_mul, one_mul] using
    (TensorProduct.lid_tmul (R := ℤ) (M := ℤ) (1 : ℤ) (1 : ℤ))

example : degreeTwoDetector ((K ⊗ K).d 1 2 oddInput) = -1 := by
  have h : (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num) ≫
      (K ⊗ K).d 1 2) ≫ degreeTwoDetector =
        -((𝟙 V ⊗ₘ nilpotent) ≫ productDetector) := by
    erw [oddDifferential]
    simp only [Preadditive.neg_comp, Category.assoc, degreeTwoDetector_ι]
  have hv := congrArg
    (fun f : MonoidalCategory.tensorObj V V ⟶ ModuleCat.of ℤ ℤ => f.hom (a ⊗ₜ[ℤ] a)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, pure_product, oddInput] using! hv

example : (-1 : ℤ) ≠ 1 := by norm_num


private def evenInput : (K ⊗ K).X 2 :=
  (HomologicalComplex.ιTensorObj K K 2 0 2 (by norm_num)).hom (a ⊗ₜ[ℤ] a)

private def degreeThreeDetector : (K ⊗ K).X 3 ⟶ ModuleCat.of ℤ ℤ :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.up ℤ)
    (fun p q _ => if p = 2 ∧ q = 1 then productDetector else 0)

private lemma K_d_two_three : K.d 2 3 = 0 := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then nilpotent else 0) 2 (2 + 1) = 0
  rw [CochainComplex.of_d]
  rfl

private lemma degreeThreeDetector_ι :
    HomologicalComplex.ιTensorObj K K 2 1 3 (by norm_num) ≫ degreeThreeDetector =
      productDetector := by
  dsimp only [degreeThreeDetector]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  rfl

private lemma evenDifferential :
    HomologicalComplex.ιTensorObj K K 2 0 2 (by norm_num) ≫ (K ⊗ K).d 2 3 =
      (𝟙 V ⊗ₘ nilpotent) ≫ HomologicalComplex.ιTensorObj K K 2 1 3 (by norm_num) := by
  have h := HomologicalComplex.ι_tensorObj_d K K 2 0 2 (by norm_num)
  have h23 : K.d 2 (2 + 1) = 0 := K_d_two_three
  have h01 : K.d 0 (0 + 1) = nilpotent := K_d_zero_one
  have hs : (2 : ℤ).negOnePow = (1 : ℤˣ) := by decide
  erw [h23, h01] at h
  simp only [CategoryTheory.Functor.map_zero, NatTrans.app_zero, zero_comp, zero_add,
    hs, Units.smul_def, Units.val_one, one_smul] at h
  simpa only [MonoidalCategory.id_tensorHom] using! h

private lemma even_value : degreeThreeDetector ((K ⊗ K).d 2 3 evenInput) = 1 := by
  have h : (HomologicalComplex.ιTensorObj K K 2 0 2 (by norm_num) ≫
      (K ⊗ K).d 2 3) ≫ degreeThreeDetector =
        (𝟙 V ⊗ₘ nilpotent) ≫ productDetector := by
    erw [evenDifferential]
    simp only [Category.assoc, degreeThreeDetector_ι]
  have hv := congrArg
    (fun f : MonoidalCategory.tensorObj V V ⟶ ModuleCat.of ℤ ℤ => f.hom (a ⊗ₜ[ℤ] a)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, pure_product, evenInput] using! hv

example : degreeThreeDetector ((K ⊗ K).d 2 3 evenInput) = 1 ∧
    degreeThreeDetector ((K ⊗ K).d 2 3 evenInput) ≠ -1 := by
  refine ⟨even_value, ?_⟩
  rw [even_value]
  norm_num

end MathlibExtTest.CochainTensorPowers
