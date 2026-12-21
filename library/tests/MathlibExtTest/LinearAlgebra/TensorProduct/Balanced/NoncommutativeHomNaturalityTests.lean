/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroupAdjunction
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Noncommutative coordinates for balanced tensor–Hom naturality

Multiplication in the ring of two-by-two integer matrices descends through
balanced tensor–Hom currying. Matrix units witness noncommutativity, zero
products of nonzero factors and a nonzero balanced class. Nonidentity left
multiplication consumes the source and target naturality laws. Categorical tensor–Hom
adjunctions, both bifunctor variables and nonidentity coefficient inclusion are evaluated on
these same nonzero matrix classes.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct.Balanced

namespace MathlibExtTest.BalancedHomMatrix

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private abbrev Q := TensorProduct.Balanced ℤ M M M

private instance : SMulCommClass M Mᵐᵒᵖ M where
  smul_comm a b x := by
    change a * (x * b.unop) = (a * x) * b.unop
    exact (mul_assoc a x b.unop).symm

private instance : Module Mᵐᵒᵖ (CoefficientHom.Hom M M M) :=
  CoefficientHom.homModule M M M M

private instance : Module Mᵐᵒᵖ Q := rightModule ℤ M M M M

private def leftMul (a : M) : M →ₗ[Mᵐᵒᵖ] M where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := by
    change a * (x * r.unop) = (a * x) * r.unop
    exact (mul_assoc a x r.unop).symm

private def productCurry : M →ₗ[Mᵐᵒᵖ] CoefficientHom.Hom M M M where
  toFun := leftMul
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (x + y) * z = x * z + y * z
    exact add_mul x y z
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change leftMul (r • x) y = (r • leftMul x) y
    rw [CoefficientHom.homModule_smul_apply M M M M]
    change (x * r.unop) * y = x * (r.unop * y)
    exact mul_assoc x r.unop y

private def productTensor : Q →ₗ[Mᵐᵒᵖ] M :=
  (CoefficientHom.tensorHomEquiv M M M M M).symm productCurry

private lemma productTensor_mk (x y : M) :
    productTensor (mk ℤ M M M x y) = x * y := by
  exact CoefficientHom.tensorHomEquiv_symm_mk
    (R := M) (S := M) (B := M) (A := M) (C := M) productCurry x y

private def e (i j : Fin 2) : M := fun x y => if x = i ∧ y = j then 1 else 0
private abbrev e00 := e 0 0
private abbrev e01 := e 0 1
private abbrev e10 := e 1 0
private abbrev e11 := e 1 1

private lemma e01_mul_e10 : e01 * e10 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply, Fin.sum_univ_two]

private lemma e10_mul_e01 : e10 * e01 = e11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply, Fin.sum_univ_two]

private lemma e00_square : e00 * e00 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply, Fin.sum_univ_two]

private lemma e10_mul_e00 : e10 * e00 = e10 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply, Fin.sum_univ_two]

private lemma e01_square : e01 * e01 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.mul_apply, Fin.sum_univ_two]

example : e01 ≠ 0 := by
  intro h
  have hv := congrArg (fun x : M => x 0 1) h
  norm_num [e] at hv

example : productTensor (mk ℤ M M M e01 e10) = e00 := by
  rw [productTensor_mk, e01_mul_e10]

example : productTensor (mk ℤ M M M e10 e01) = e11 := by
  rw [productTensor_mk, e10_mul_e01]

example : e01 ≠ 0 ∧ productTensor (mk ℤ M M M e01 e01) = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun x : M => x 0 1) h
    norm_num [e] at hv
  · rw [productTensor_mk, e01_square]

example : mk ℤ M M M e01 e10 ≠ 0 := by
  intro h
  have hv := congrArg productTensor h
  rw [productTensor_mk, map_zero, e01_mul_e10] at hv
  have hc := congrArg (fun x : M => x 0 0) hv
  norm_num [e] at hc

example : leftMul e01 ≠ (LinearMap.id : M →ₗ[Mᵐᵒᵖ] M) := by
  intro h
  have hv := DFunLike.congr_fun h e10
  have hc := congrArg (fun x : M => x 0 0) hv
  norm_num [leftMul, e, Matrix.mul_apply, Fin.sum_univ_two] at hc

example :
    ((CoefficientHom.tensorHomEquiv M M M M M).symm
      (productCurry.comp (leftMul e01))) (mk ℤ M M M e10 e00) = e00 := by
  rw [CoefficientHom.tensorHomEquiv_naturality_left_symm]
  change productTensor
    (CoefficientHom.tensorMap (R := M) (S := M) (B := M)
      (leftMul e01) (mk ℤ M M M e10 e00)) = e00
  rw [CoefficientHom.tensorMap_mk, productTensor_mk]
  change (e01 * e10) * e00 = e00
  rw [e01_mul_e10, e00_square]

example :
    productTensor (CoefficientHom.tensorMap (R := M) (S := M) (B := M)
      (leftMul e01) (mk ℤ M M M e10 e00)) = e00 := by
  rw [CoefficientHom.tensorMap_mk, productTensor_mk]
  change (e01 * e10) * e00 = e00
  rw [e01_mul_e10, e00_square]

example :
    (CoefficientHom.tensorHomEquiv M M M M M
      ((leftMul e10).comp productTensor)) e01 e10 = e10 ∧
    ((CoefficientHom.map M M M (leftMul e10)).comp
      (CoefficientHom.tensorHomEquiv M M M M M productTensor)) e01 e10 = e10 := by
  have hvalue : (CoefficientHom.tensorHomEquiv M M M M M
      ((leftMul e10).comp productTensor)) e01 e10 = e10 := by
    rw [CoefficientHom.tensorHomEquiv_apply]
    change e10 * productTensor (mk ℤ M M M e01 e10) = e10
    rw [productTensor_mk, e01_mul_e10, e10_mul_e00]
  constructor
  · exact hvalue
  · have h := CoefficientHom.tensorHomEquiv_naturality_right
      (R := M) (S := M) (B := M) productTensor (leftMul e10)
    exact (congrArg (fun F : M →ₗ[Mᵐᵒᵖ] CoefficientHom.Hom M M M => F e01 e10)
      h).symm.trans hvalue

universe u v

-- Construct the pure class before specializing the two possibly equal matrix carriers.
-- The first module keeps its integer action; the second uses the bifunctor's restriction.
private def bifunctorPure (R : Type u) [Ring R] (A : ModuleCat.{v} Rᵐᵒᵖ)
    (B : ModuleCat.{v} R) (a : A) (b : B) :
    ((ModuleCat.BalancedTensor.bifunctor R).obj A).obj B := by
  letI : Module ℤ B := Module.compHom B (algebraMap ℤ R)
  exact TensorProduct.Balanced.mk ℤ R A B a b

private abbrev MR : ModuleCat Mᵐᵒᵖ := ModuleCat.of Mᵐᵒᵖ M
private abbrev ML : ModuleCat M := ModuleCat.of M M
private abbrev IG : AddCommGrpCat := AddCommGrpCat.of M

private def productTensorCat : ModuleCat.BalancedTensorRight.tensorObj M M M MR ⟶ MR :=
  ModuleCat.ofHom productTensor

-- The abstract categorical instances are obtained from the actual bimodule adjunction.
example : (ModuleCat.BalancedTensorRight.tensorFunctor M M M).Additive := inferInstance
example : (ModuleCat.BalancedTensorRight.homFunctor M M M).Additive := inferInstance
example : (ModuleCat.BalancedTensorRight.tensorFunctor M M M).IsLeftAdjoint := inferInstance
example : (ModuleCat.BalancedTensor.bifunctor M).Additive := inferInstance
example : ((ModuleCat.BalancedTensor.bifunctor M).obj MR).Additive := inferInstance
example : (ModuleCat.BalancedTensor.groupBifunctor M).Additive := inferInstance
example : ((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).Additive := inferInstance
example : (ModuleCat.BalancedTensor.groupHomFunctor M ML).Additive := inferInstance
example : ((ModuleCat.BalancedTensor.groupBifunctor M).flip.obj ML).IsLeftAdjoint :=
  inferInstance

example :
    ((ModuleCat.BalancedTensorRight.tensorAdjunction M M M).homEquiv MR MR
      productTensorCat).hom e01 e10 = e00 := by
  simp only [ModuleCat.BalancedTensorRight.tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (ModuleCat.BalancedTensorRight.tensorHomEquiv M M M MR MR
    productTensorCat).hom e01 e10 = e00
  rw [ModuleCat.BalancedTensorRight.tensorHomEquiv_apply]
  exact (productTensor_mk e01 e10).trans e01_mul_e10

example :
    (((ModuleCat.BalancedTensorRight.tensorAdjunction M M M).homEquiv MR MR).symm
      (ModuleCat.BalancedTensorRight.tensorHomEquiv M M M MR MR productTensorCat)).hom
        (mk ℤ M M M e01 e10) = e00 := by
  simp only [ModuleCat.BalancedTensorRight.tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((ModuleCat.BalancedTensorRight.tensorHomEquiv M M M MR MR).symm
    (ModuleCat.BalancedTensorRight.tensorHomEquiv M M M MR MR productTensorCat)).hom
      (mk ℤ M M M e01 e10) = e00
  rw [AddEquiv.symm_apply_apply]
  exact (productTensor_mk e01 e10).trans e01_mul_e10

private def includeSecond : M →ₗ[Mᵐᵒᵖ] M × M :=
  LinearMap.inr Mᵐᵒᵖ M M

private lemma includeSecond_left (r x : M) : includeSecond (r • x) = r • includeSecond x := by
  change (0, r * x) = (r * 0, r * x)
  rw [mul_zero]

private instance : SMulCommClass M Mᵐᵒᵖ (M × M) where
  smul_comm r s x := by
    apply Prod.ext
    · exact (mul_assoc r x.1 s.unop).symm
    · exact (mul_assoc r x.2 s.unop).symm

private instance : Module Mᵐᵒᵖ (CoefficientHom.Hom M (M × M) M) :=
  CoefficientHom.homModule M M (M × M) M

private def secondProductCurry : M →ₗ[Mᵐᵒᵖ] CoefficientHom.Hom M (M × M) M where
  toFun x := (leftMul x).comp (LinearMap.snd Mᵐᵒᵖ M M)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (x + y) * z.2 = x * z.2 + y * z.2
    exact add_mul x y z.2
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    rw [CoefficientHom.homModule_smul_apply]
    change (x * r.unop) * z.2 = x * (r.unop * z.2)
    exact mul_assoc x r.unop z.2

private instance : Module Mᵐᵒᵖ (TensorProduct.Balanced ℤ M M (M × M)) :=
  rightModule ℤ M M M (M × M)

private def secondProductTensor :
    TensorProduct.Balanced ℤ M M (M × M) →ₗ[Mᵐᵒᵖ] M :=
  (CoefficientHom.tensorHomEquiv M M (M × M) M M).symm secondProductCurry

private lemma secondProductTensor_mk (x : M) (y : M × M) :
    secondProductTensor (mk ℤ M M (M × M) x y) = x * y.2 :=
  CoefficientHom.tensorHomEquiv_symm_mk secondProductCurry x y

-- Choosing the first coordinate instead of the second would turn E₀₀ into zero.
example : includeSecond e10 = (0, e10) ∧ includeSecond e10 ≠ (e10, 0) := by
  constructor
  · rfl
  · intro h
    have hv := congrArg (fun x : M × M => x.2 1 0) h
    norm_num [includeSecond, e] at hv

example :
    (CoefficientHom.tensorHomEquiv M M M M M
      (secondProductTensor.comp
        (CoefficientHom.coefficientTensorMap (R := M) (S := M) (B := M) (B' := M × M)
          (A := M) includeSecond includeSecond_left))) e01 e10 = e00 ∧
    ((CoefficientHom.precomp (R := M) (S := M) (B := M) (B' := M × M) (C := M)
      includeSecond includeSecond_left).comp
        (CoefficientHom.tensorHomEquiv M M (M × M) M M secondProductTensor))
          e01 e10 = e00 := by
  have hvalue :
      (CoefficientHom.tensorHomEquiv M M M M M
        (secondProductTensor.comp
          (CoefficientHom.coefficientTensorMap (R := M) (S := M) (B := M) (B' := M × M)
            (A := M) includeSecond includeSecond_left))) e01 e10 = e00 := by
    rw [CoefficientHom.tensorHomEquiv_apply]
    change secondProductTensor
      (CoefficientHom.coefficientTensorMap (R := M) (S := M) (B := M) (B' := M × M)
        (A := M) includeSecond includeSecond_left (mk ℤ M M M e01 e10)) = e00
    rw [CoefficientHom.coefficientTensorMap_mk, secondProductTensor_mk]
    change e01 * e10 = e00
    exact e01_mul_e10
  constructor
  · exact hvalue
  · have h := CoefficientHom.tensorHomEquiv_naturality_coefficient
      (R := M) (S := M) (B := M) (B' := M × M) (A := M) (C := M)
      includeSecond includeSecond_left secondProductTensor
    exact (congrArg (fun F : M →ₗ[Mᵐᵒᵖ] CoefficientHom.Hom M M M => F e01 e10)
      h).symm.trans hvalue

private def rightMul (a : M) : M →ₗ[M] M where
  toFun x := x * a
  map_add' x y := add_mul x y a
  map_smul' r x := by
    change (r * x) * a = r * (x * a)
    exact mul_assoc r x a

example :
    (((ModuleCat.BalancedTensor.bifunctor M).map (ModuleCat.ofHom (leftMul e01))).app ML).hom
      (bifunctorPure M MR ML e10 e00) = bifunctorPure M MR ML e00 e00 := by
  have h :
      (((ModuleCat.BalancedTensor.bifunctor M).map (ModuleCat.ofHom (leftMul e01))).app ML).hom
        (bifunctorPure M MR ML e10 e00) = bifunctorPure M MR ML (leftMul e01 e10) e00 := by
    simpa only [bifunctorPure] using!
      ModuleCat.BalancedTensor.bifunctor_map_mk M (ModuleCat.ofHom (leftMul e01)) ML e10 e00
  exact h.trans (congrArg (fun x : M => bifunctorPure M MR ML x e00) e01_mul_e10)

example :
    (((ModuleCat.BalancedTensor.bifunctor M).obj MR).map
      (ModuleCat.ofHom (rightMul e10))).hom (bifunctorPure M MR ML e00 e01) =
        bifunctorPure M MR ML e00 e00 := by
  have h :
      (((ModuleCat.BalancedTensor.bifunctor M).obj MR).map
        (ModuleCat.ofHom (rightMul e10))).hom (bifunctorPure M MR ML e00 e01) =
          bifunctorPure M MR ML e00 (rightMul e10 e01) := by
    simpa only [bifunctorPure] using!
      ModuleCat.BalancedTensor.map_mk ℤ M MR (ModuleCat.ofHom (rightMul e10)) e00 e01
  exact h.trans (congrArg (fun x : M => bifunctorPure M MR ML e00 x) e01_mul_e10)

example :
    (((ModuleCat.BalancedTensor.groupBifunctor M).map
      (ModuleCat.ofHom (leftMul e01))).app ML).hom (bifunctorPure M MR ML e10 e00) =
        bifunctorPure M MR ML e00 e00 := by
  have h :
      (((ModuleCat.BalancedTensor.groupBifunctor M).map
        (ModuleCat.ofHom (leftMul e01))).app ML).hom (bifunctorPure M MR ML e10 e00) =
          bifunctorPure M MR ML (leftMul e01 e10) e00 := by
    simpa only [bifunctorPure] using!
      ModuleCat.BalancedTensor.groupBifunctor_map_mk M
        (ModuleCat.ofHom (leftMul e01)) ML e10 e00
  exact h.trans (congrArg (fun x : M => bifunctorPure M MR ML x e00) e01_mul_e10)

example :
    (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
      (ModuleCat.ofHom (rightMul e10))).hom (bifunctorPure M MR ML e00 e01) =
        bifunctorPure M MR ML e00 e00 := by
  have h :
      (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
        (ModuleCat.ofHom (rightMul e10))).hom (bifunctorPure M MR ML e00 e01) =
          bifunctorPure M MR ML e00 (rightMul e10 e01) := by
    simpa only [bifunctorPure] using!
      ModuleCat.BalancedTensor.groupBifunctor_obj_map_mk M MR
        (ModuleCat.ofHom (rightMul e10)) e00 e01
  exact h.trans (congrArg (fun x : M => bifunctorPure M MR ML e00 x) e01_mul_e10)

private def groupProductCurry :
    letI := ChainComplex.homGroupModule M ML IG
    MR →ₗ[Mᵐᵒᵖ] ((forget₂ (ModuleCat M) AddCommGrpCat).obj ML ⟶ IG) := by
  letI := ChainComplex.homGroupModule M ML IG
  refine { toFun := fun m => AddCommGrpCat.ofHom ?_, map_add' := ?_, map_smul' := ?_ }
  · exact
      { toFun := fun n => (m : M) * (n : M)
        map_zero' := mul_zero m
        map_add' := fun n n' => mul_add m n n' }
  · intro m m'
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change (m + m') * n = m * n + m' * n
    exact add_mul m m' n
  · intro r m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    rw [ChainComplex.homGroupModule_smul_apply]
    change (m * r.unop) * n = m * (r.unop * n)
    exact mul_assoc m r.unop n

private def groupProductCurryCat : MR ⟶ ModuleCat.BalancedTensor.groupHomObj M ML IG := by
  letI := ChainComplex.homGroupModule M ML IG
  exact ModuleCat.ofHom groupProductCurry

private def productGroup : ((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).obj ML ⟶ IG :=
  ModuleCat.BalancedTensor.groupUncurry M MR ML IG groupProductCurry

private lemma productGroup_pure (x y : M) :
    productGroup.hom (bifunctorPure M MR ML x y) = x * y := by
  simpa only [productGroup, bifunctorPure] using!
    ModuleCat.BalancedTensor.groupUncurry_mk M MR ML IG groupProductCurry x y

example :
    (ModuleCat.BalancedTensor.groupTensorHomEquiv M MR ML IG productGroup e01).hom e10 =
      e00 := by
  change (ModuleCat.BalancedTensor.groupCurry M MR ML IG productGroup e01).hom e10 = _
  exact (ModuleCat.BalancedTensor.groupCurry_mk M MR ML IG productGroup e01 e10).trans
    ((productGroup_pure e01 e10).trans e01_mul_e10)

example :
    ((ModuleCat.BalancedTensor.groupTensorHomEquiv M MR ML IG).symm
      (ModuleCat.BalancedTensor.groupTensorHomEquiv M MR ML IG productGroup)).hom
        (bifunctorPure M MR ML e01 e10) = e00 := by
  rw [AddEquiv.symm_apply_apply]
  exact (productGroup_pure e01 e10).trans e01_mul_e10

example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG productGroup).hom
      e01).hom e10 = e00 := by
  simp only [ModuleCat.BalancedTensor.groupTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (ModuleCat.BalancedTensor.groupCurry M MR ML IG productGroup e01).hom e10 = _
  exact (ModuleCat.BalancedTensor.groupCurry_mk M MR ML IG productGroup e01 e10).trans
    ((productGroup_pure e01 e10).trans e01_mul_e10)

example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG).symm
      ((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG productGroup)).hom
        (bifunctorPure M MR ML e01 e10) = e00 := by
  rw [Equiv.symm_apply_apply]
  exact (productGroup_pure e01 e10).trans e01_mul_e10

-- The categorical naturality paths also evaluate nonidentity source and target maps.
example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG
      ((((ModuleCat.BalancedTensor.groupBifunctor M).map
        (ModuleCat.ofHom (leftMul e01))).app ML) ≫ productGroup)).hom e10).hom e00 = e00 := by
  simp only [ModuleCat.BalancedTensor.groupTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (ModuleCat.BalancedTensor.groupCurry M MR ML IG
    ((((ModuleCat.BalancedTensor.groupBifunctor M).map
      (ModuleCat.ofHom (leftMul e01))).app ML) ≫ productGroup) e10).hom e00 = e00
  have hmap :
      ((((ModuleCat.BalancedTensor.groupBifunctor M).map
        (ModuleCat.ofHom (leftMul e01))).app ML).hom (bifunctorPure M MR ML e10 e00)) =
          bifunctorPure M MR ML (leftMul e01 e10) e00 := by
    simpa only [bifunctorPure] using!
      ModuleCat.BalancedTensor.groupBifunctor_map_mk M
        (ModuleCat.ofHom (leftMul e01)) ML e10 e00
  have h := ModuleCat.BalancedTensor.groupCurry_mk M MR ML IG
    ((((ModuleCat.BalancedTensor.groupBifunctor M).map
      (ModuleCat.ofHom (leftMul e01))).app ML) ≫ productGroup) e10 e00
  apply h.trans
  change productGroup.hom
    ((((ModuleCat.BalancedTensor.groupBifunctor M).map
      (ModuleCat.ofHom (leftMul e01))).app ML).hom (bifunctorPure M MR ML e10 e00)) = e00
  rw [hmap, productGroup_pure]
  change (e01 * e10) * e00 = e00
  rw [e01_mul_e10, e00_square]

example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG
      (productGroup ≫ AddCommGrpCat.ofHom (leftMul e10).toAddMonoidHom)).hom e01).hom e10 =
        e10 := by
  simp only [ModuleCat.BalancedTensor.groupTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (ModuleCat.BalancedTensor.groupCurry M MR ML IG
    (productGroup ≫ AddCommGrpCat.ofHom (leftMul e10).toAddMonoidHom) e01).hom e10 = e10
  have h := ModuleCat.BalancedTensor.groupCurry_mk M MR ML IG
    (productGroup ≫ AddCommGrpCat.ofHom (leftMul e10).toAddMonoidHom) e01 e10
  apply h.trans
  change e10 * productGroup.hom (bifunctorPure M MR ML e01 e10) = e10
  rw [productGroup_pure, e01_mul_e10, e10_mul_e00]

-- These inverse inputs are multiplication maps constructed independently of currying.
example :
    (((ModuleCat.BalancedTensorRight.tensorAdjunction M M M).homEquiv MR MR).symm
      (ModuleCat.ofHom productCurry)).hom (mk ℤ M M M e01 e10) = e00 := by
  simp only [ModuleCat.BalancedTensorRight.tensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change ((ModuleCat.BalancedTensorRight.tensorHomEquiv M M M MR MR).symm
    (ModuleCat.ofHom productCurry)).hom (mk ℤ M M M e01 e10) = e00
  let g : MR ⟶ ModuleCat.BalancedTensorRight.homObj M M M MR :=
    ModuleCat.ofHom productCurry
  exact (ModuleCat.BalancedTensorRight.tensorHomEquiv_symm_mk M M M MR MR
    g e01 e10).trans e01_mul_e10

example :
    ((ModuleCat.BalancedTensor.groupTensorHomEquiv M MR ML IG).symm groupProductCurry).hom
      (bifunctorPure M MR ML e01 e10) = e00 := by
  exact (productGroup_pure e01 e10).trans e01_mul_e10

example :
    ((ModuleCat.BalancedTensor.groupTensorHomEquiv M MR ML IG).symm groupProductCurry).hom
      (bifunctorPure M MR ML e10 e01) = e11 := by
  exact (productGroup_pure e10 e01).trans e10_mul_e01

example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG).symm
      groupProductCurryCat).hom (bifunctorPure M MR ML e01 e10) = e00 := by
  simp only [ModuleCat.BalancedTensor.groupTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change productGroup.hom (bifunctorPure M MR ML e01 e10) = e00
  exact (productGroup_pure e01 e10).trans e01_mul_e10

example :
    (((ModuleCat.BalancedTensor.groupTensorAdjunction M ML).homEquiv MR IG).symm
      groupProductCurryCat).hom (bifunctorPure M MR ML e10 e01) = e11 := by
  simp only [ModuleCat.BalancedTensor.groupTensorAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change productGroup.hom (bifunctorPure M MR ML e10 e01) = e11
  exact (productGroup_pure e10 e01).trans e10_mul_e01

-- Coefficient precomposition is evaluated on the right-linear additive Hom action.
example :
    (ModuleCat.BalancedTensor.groupCurry M MR ML IG
      (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
        (ModuleCat.ofHom (rightMul e10)) ≫ productGroup) e10).hom e01 = e10 ∧
    ((ModuleCat.BalancedTensor.homGroupPrecomp M (ModuleCat.ofHom (rightMul e10)) IG).comp
      (ModuleCat.BalancedTensor.groupCurry M MR ML IG productGroup) e10).hom e01 = e10 := by
  let := ChainComplex.homGroupModule M ML IG
  let p : ((ModuleCat.BalancedTensor.bifunctor M).obj MR).obj ML →+ IG := productGroup.hom
  let k : ((ModuleCat.BalancedTensor.bifunctor M).obj MR).obj ML →+
      ((ModuleCat.BalancedTensor.bifunctor M).obj MR).obj ML :=
    (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
      (ModuleCat.ofHom (rightMul e10))).hom
  have hmap : k (bifunctorPure M MR ML e10 e01) =
      bifunctorPure M MR ML e10 (rightMul e10 e01) := by
    simpa only [k, bifunctorPure] using!
      ModuleCat.BalancedTensor.groupBifunctor_obj_map_mk M MR
        (ModuleCat.ofHom (rightMul e10)) e10 e01
  have hp : p (k (bifunctorPure M MR ML e10 e01)) = e10 := by
    have h := (congrArg p hmap).trans (productGroup_pure e10 (rightMul e10 e01))
    apply h.trans
    change e10 * (e01 * e10) = e10
    rw [e01_mul_e10, e10_mul_e00]
  have hvalue :
      (ModuleCat.BalancedTensor.groupCurry M MR ML IG
        (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
          (ModuleCat.ofHom (rightMul e10)) ≫ productGroup) e10).hom e01 = e10 :=
    (ModuleCat.BalancedTensor.groupCurry_mk M MR ML IG
      (((ModuleCat.BalancedTensor.groupBifunctor M).obj MR).map
        (ModuleCat.ofHom (rightMul e10)) ≫ productGroup) e10 e01).trans hp
  constructor
  · exact hvalue
  · have hn := ModuleCat.BalancedTensor.groupCurry_naturality_coefficient M MR IG
      (ModuleCat.ofHom (rightMul e10)) productGroup
    let eval := fun q : MR →ₗ[Mᵐᵒᵖ]
      ((forget₂ (ModuleCat M) AddCommGrpCat).obj ML ⟶ IG) => (q e10).hom e01
    exact (congrArg eval hn).symm.trans hvalue

end MathlibExtTest.BalancedHomMatrix
