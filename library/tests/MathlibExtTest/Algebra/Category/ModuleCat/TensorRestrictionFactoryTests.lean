/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.TensorRestriction.RingHom
import MathlibExt.Algebra.Category.ModuleCat.TensorRestrictionCoherence
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ULift

/-!
# Restricted-coefficient tensor factories on lifted torsion modules

Use the noninjective scalar map ℤ → ZMod 6, a coefficient pair in universe one and an integer
input in universe two. Twice the second coefficient and multiplication by two on
the input are genuine nonzero maps. The coefficient map is not surjective. Both orders of
the factory square have detected value four.

Forward base-change cancellation is evaluated on the independently formed tensor
2 ⊗ (2 ⊗ 1), and inverse cancellation on 2 ⊗ 1. The coefficient-natural cancellation square
and its factory component retain those actual values. No point is chosen through an inverse
comparison to make the tests hold.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory ModuleCat.TensorRestriction
open scoped TensorProduct ChangeOfRings

namespace MathlibExtTest.TensorRestrictionFactories

private abbrev R := ℤ
private abbrev S := ZMod 6
private abbrev scalarMap : R →+* S := Int.castRingHom S
private instance : Algebra R S := scalarMap.toAlgebra

private abbrev M : ModuleCat.{1} S := ModuleCat.of S (ULift.{1} (S × S))
private abbrev N : ModuleCat.{1} S := ModuleCat.of S (ULift.{1} S)
private abbrev L : ModuleCat.{2} R := ModuleCat.of R (ULift.{2} ℤ)

private instance : Module R M := restrictModule R S M
private instance : Module R N := restrictModule R S N
private instance : IsScalarTower R S M := inferInstance
private instance : IsScalarTower R S N := inferInstance
private instance : SMulCommClass R S M := inferInstance
private instance : SMulCommClass R S N := inferInstance

private abbrev coefficientMap : M ⟶ N := ModuleCat.ofHom
  { toFun m := ULift.up ((2 : S) * m.down.2)
    map_add' x y := by
      apply ULift.ext
      exact mul_add (2 : S) x.down.2 y.down.2
    map_smul' r x := by
      apply ULift.ext
      change (2 : S) * (r * x.down.2) = r * ((2 : S) * x.down.2)
      exact mul_left_comm (2 : S) r x.down.2 }

private abbrev inputMap : L ⟶ L :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : L →ₗ[R] L))

private abbrev m : M := ULift.up ((1 : S), (1 : S))
private abbrev n : N := ULift.up (2 : S)
private abbrev l1 : L := ULift.up (1 : ℤ)
private abbrev l2 : L := ULift.up (2 : ℤ)

private abbrev TM := functorAt.{0, 0, 1, 2} R S M
private abbrev TN := functorAt.{0, 0, 1, 2} R S N
private abbrev coefficients := factory.{0, 0, 1, 2} R S
private abbrev extended := extendedFactory.{0, 0, 1, 2} R S
private abbrev cM := cancellationNatIso.{0, 0, 1, 2} R S M
private abbrev cN := cancellationNatIso.{0, 0, 1, 2} R S N

private abbrev coefficientTensor : TM.obj L := m ⊗ₜ[R] l1
private abbrev targetTensor : TN.obj L := n ⊗ₜ[R] l1
private abbrev doubledTensor : TN.obj L := n ⊗ₜ[R] l2
private abbrev extendedTensor : (extended.obj N).obj L := n ⊗ₜ[S] ((2 : S) ⊗ₜ[R] l1)
private abbrev extendedM : (extended.obj M).obj L := m ⊗ₜ[S] ((2 : S) ⊗ₜ[R] l1)

private abbrev detector :
    letI : Module R (N ⊗[R] L) := TensorProduct.leftModule
    N ⊗[R] L →ₗ[R] N :=
  letI : Module R (N ⊗[R] L) := TensorProduct.leftModule
  letI : Module R (N ⊗[R] R) := TensorProduct.leftModule
  (TensorProduct.rid R N).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : N →ₗ[R] N)
      (ULift.moduleEquiv : L ≃ₗ[R] ℤ).toLinearMap)

private lemma detector_tmul (a : N) (b : L) :
    detector (a ⊗ₜ[R] b) = b.down • a := by
  simp only [detector, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.rid_tmul]
  have h := TensorProduct.rid_tmul (R := R) (M := ULift.{1} S) a b.down
  have hInt := int_smul_eq_zsmul (restrictModule R S N) b.down a
  simpa only [ULift.moduleEquiv_apply] using! h.trans hInt

private lemma coefficient_value : coefficientMap.hom m = n := rfl
private lemma input_value : inputMap.hom l1 = l2 := rfl

private lemma coefficient_tensor_value :
    (((coefficients.map coefficientMap).app L).hom coefficientTensor) = targetTensor := by
  simpa only [coefficient_value] using!
    (coefficientMapAt_tmul R S coefficientMap L m l1)

private lemma input_tensor_value : (TN.map inputMap).hom targetTensor = doubledTensor := by
  simpa only [input_value] using! (functorAt_map_tmul R S N inputMap n l1)

private lemma doubled_detector : (detector doubledTensor).down = (4 : S) := by
  rw [detector_tmul]
  change scalarMap (2 : ℤ) * (2 : S) = (4 : S)
  decide

private lemma cancel_value : (cN.hom.app L).hom extendedTensor =
    ((2 : S) • n) ⊗ₜ[R] l1 := by
  simpa only [extendedTensor] using! (cancellationLinearEquiv_tmul R S N L n (2 : S) l1)

private lemma extended_coefficient_value :
    (((extended.map coefficientMap).app L).hom extendedM) = extendedTensor := by
  simpa only [coefficient_value] using!
    (show (ModuleCat.tensorHomAt S coefficientMap
        (𝟙 ((ModuleCat.extendScalars (algebraMap R S)).obj L))).hom
          (m ⊗ₜ[S] ((2 : S) ⊗ₜ[R] l1)) =
        coefficientMap.hom m ⊗ₜ[S]
          (ModuleCat.Hom.hom (𝟙 ((ModuleCat.extendScalars (algebraMap R S)).obj L)))
            ((2 : S) ⊗ₜ[R] l1) from TensorProduct.map_tmul _ _ _ _)

example : TM.Additive := inferInstance

example : (functorForMap.{0, 0, 1, 2} scalarMap N).Additive := inferInstance

example : coefficientMap ≠ 0 := by
  intro h
  have hv := congrArg (fun f : M ⟶ N => f.hom m) h
  change n = 0 at hv
  have hz := congrArg ULift.down hv
  exact (by decide : (2 : S) ≠ 0) hz

example : ¬ Function.Surjective coefficientMap.hom := by
  intro h
  obtain ⟨x, hx⟩ := h (ULift.up (1 : S))
  have he : (2 : S) * x.down.2 = 1 := congrArg ULift.down hx
  let q : S →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) _
  have hq := congrArg q he
  rw [map_mul, map_one] at hq
  have htwo : q (2 : S) = 0 := (map_natCast q 2).trans (by decide)
  rw [htwo, zero_mul] at hq
  exact zero_ne_one hq

example : inputMap ≠ 0 := by
  intro h
  have hv := congrArg (fun f : L ⟶ L => f.hom l1) h
  change l2 = 0 at hv
  have hz := congrArg ULift.down hv
  exact (by decide : (2 : ℤ) ≠ 0) hz

example : (((factoryForMap.{0, 0, 1, 2} scalarMap).map coefficientMap).app L).hom
    coefficientTensor = targetTensor := by
  simpa only [coefficient_value] using!
    (factoryForMap_map_tmul scalarMap coefficientMap L m l1)

example : ((functorForMap.{0, 0, 1, 2} scalarMap N).map inputMap).hom
    targetTensor = doubledTensor := by
  simpa only [input_value] using! (functorForMap_map_tmul scalarMap N inputMap n l1)

example : TM.map inputMap ≫ (coefficients.map coefficientMap).app L =
    (coefficients.map coefficientMap).app L ≫ TN.map inputMap :=
  (coefficients.map coefficientMap).naturality inputMap

example : (detector ((TN.map inputMap).hom
    (((coefficients.map coefficientMap).app L).hom coefficientTensor))).down = (4 : S) := by
  rw [coefficient_tensor_value, input_tensor_value]
  exact doubled_detector

example : (detector (((coefficients.map coefficientMap).app L).hom
    ((TM.map inputMap).hom coefficientTensor))).down = (4 : S) := by
  have h := (coefficients.map coefficientMap).naturality inputMap
  have hv := congrArg (fun f : TM.obj L ⟶ TN.obj L => f.hom coefficientTensor) h
  change (((coefficients.map coefficientMap).app L).hom
      ((TM.map inputMap).hom coefficientTensor)) =
    (TN.map inputMap).hom (((coefficients.map coefficientMap).app L).hom coefficientTensor) at hv
  rw [hv, coefficient_tensor_value, input_tensor_value]
  exact doubled_detector

example : (detector ((cN.hom.app L).hom extendedTensor)).down = (4 : S) := by
  rw [cancel_value, detector_tmul]
  simp only [l1, ULift.down_up, one_smul]
  change (2 : S) * (2 : S) = (4 : S)
  decide

example : (cN.inv.app L).hom targetTensor =
    n ⊗ₜ[S] ((1 : S) ⊗ₜ[R, algebraMap R S] l1) := by
  simpa only [targetTensor] using! (cancellationNatIso_inv_tmul R S N L n l1)

example : (((cancellationFactoryIso.{0, 0, 1, 2} R S).hom.app N).app L).hom
    extendedTensor = ((2 : S) • n) ⊗ₜ[R] l1 := cancel_value

example : (extended.map coefficientMap).app L ≫ cN.hom.app L =
    cM.hom.app L ≫ (coefficients.map coefficientMap).app L :=
  cancellationNatIso_hom_coefficient R S coefficientMap L

example : (detector ((cN.hom.app L).hom
    (((extended.map coefficientMap).app L).hom extendedM))).down = (4 : S) := by
  rw [extended_coefficient_value, cancel_value, detector_tmul]
  simp only [l1, ULift.down_up, one_smul]
  change (2 : S) * (2 : S) = (4 : S)
  decide

example : (detector (((coefficients.map coefficientMap).app L).hom
    ((cM.hom.app L).hom extendedM))).down = (4 : S) := by
  have h := cancellationNatIso_hom_coefficient R S coefficientMap L
  have hv := congrArg
    (fun f : (extended.obj M).obj L ⟶ TN.obj L => f.hom extendedM) h
  change (cN.hom.app L).hom (((extended.map coefficientMap).app L).hom extendedM) =
    ((coefficients.map coefficientMap).app L).hom ((cM.hom.app L).hom extendedM) at hv
  erw [← hv, extended_coefficient_value, cancel_value, detector_tmul]
  simp only [l1, ULift.down_up, one_smul]
  change (2 : S) * (2 : S) = (4 : S)
  decide

example : (detector doubledTensor).down ≠ 0 := by
  rw [doubled_detector]
  decide

end MathlibExtTest.TensorRestrictionFactories
