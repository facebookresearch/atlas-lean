/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.Hochschild.ProperShuffleCotangentAQTarget.CoefficientLevel
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Native cotangent coordinates with nonflat polynomial coefficients

Over `B = ℚ[X]`, the coefficient module `ℚ` uses `X ↦ 1`. The original regular element `X - 1`
annihilates its unit. In `P = B[T]` augmented by `T ↦ 1`, the map `T ↦ T²` sends the native
coefficient differential tensor to the class detected as `2`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory
open ModuleCat.Algebra.Hochschild.Symmetric
open ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.AugmentedAlgebra
open scoped TensorProduct

namespace ProperCotangentNativeNonflatTests

private abbrev k := ℚ
private abbrev R := Polynomial k
private abbrev P := Polynomial R
private abbrev B : CommAlgCat.{0} k := CommAlgCat.of k R
private abbrev evalB : R →ₐ[k] ℚ := Polynomial.aeval (1 : k)
private abbrev evalT : P →ₐ[R] R := Polynomial.aeval (1 : R)
private abbrev evaluate : P →ₐ[k] ℚ := evalB.comp (evalT.restrictScalars k)
private abbrev phiB : P →ₐ[R] P := Polynomial.aeval ((Polynomial.X : P) ^ 2)
private abbrev phi : P →ₐ[k] P := phiB.restrictScalars k
private abbrev ε : P →ₐ[k] R := evalT.restrictScalars k
private abbrev U : Over B := Over.mk (CommAlgCat.ofHom ε)

private lemma augmented_square : evalT.comp phiB = evalT := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, phiB, Polynomial.aeval_X, map_pow, one_pow]
private def f : U ⟶ U := Over.homMk (CommAlgCat.ofHom phi) (by
  apply CommAlgCat.hom_ext
  change (evalT.comp phiB).restrictScalars k = evalT.restrictScalars k
  exact congrArg (fun g : P →ₐ[R] R => g.restrictScalars k) augmented_square)
private abbrev T : P := (Polynomial.X : P)
private lemma f_T : f.left.hom T = T ^ 2 := by
  change phiB (Polynomial.X : P) = (Polynomial.X : P) ^ 2
  exact Polynomial.aeval_X _

local instance : Module R ℚ := Module.compHom ℚ evalB.toRingHom
local instance : IsScalarTower k R ℚ where
  smul_assoc r b m := by
    change evalB (r • b) * m = r * (evalB b * m)
    rw [map_smul]
    exact mul_assoc r (evalB b) m
local instance : SMulCommClass k R ℚ where
  smul_comm r b m := mul_left_comm r (evalB b) m
local instance : Module P ℚ := coefficientModule k B ℚ U
local instance : IsScalarTower k P ℚ := coefficientTower k B ℚ U
local instance : SMulCommClass k P ℚ := coefficientCommutes k B ℚ U

attribute [local instance] coefficientModule coefficientCommutes coefficientTower

private abbrev regularElement : B := (Polynomial.X : R) - 1
private lemma regularElement_ne_zero : regularElement ≠ 0 := by
  intro h
  have hv := congrArg (Polynomial.aeval (0 : ℚ)) h
  simp only [regularElement, map_sub, Polynomial.aeval_X, map_one, map_zero] at hv
  norm_num at hv
private lemma annihilator : regularElement • (1 : ℚ) = 0 := by
  change evalB ((Polynomial.X : R) - 1) * 1 = 0
  simp only [map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
private lemma coefficient_not_flat : ¬ Module.Flat B ℚ := by
  intro h
  letI : Module.Flat B ℚ := h
  have hr : IsRegular regularElement := isRegular_iff_ne_zero.mpr regularElement_ne_zero
  have he : (1 : ℚ) = 0 := Module.Flat.isSMulRegular_of_isRegular (M := ℚ) hr
    (annihilator.trans (smul_zero regularElement).symm)
  exact one_ne_zero he

private def partialT : Derivation k U.left ℚ :=
  { toLinearMap := evaluate.toLinearMap.comp
      ((Polynomial.derivative : P →ₗ[R] P).restrictScalars k)
    map_one_eq_zero' := by
      change evaluate (Polynomial.derivative (1 : P)) = 0
      rw [Polynomial.derivative_one, map_zero]
    leibniz' p q := by
      change evaluate (Polynomial.derivative (p * q)) =
        evaluate p * evaluate (Polynomial.derivative q) +
          evaluate q * evaluate (Polynomial.derivative p)
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
      ring }
private abbrev differentialEval : KaehlerDifferential k U.left →ₗ[U.left] ℚ :=
  partialT.liftKaehlerDifferential
private lemma differentialEval_D (p : P) :
    differentialEval (KaehlerDifferential.D k U.left p) = evaluate (Polynomial.derivative p) :=
  Derivation.liftKaehlerDifferential_comp_D partialT p
private def paired : ℚ →ₗ[U.left] KaehlerDifferential k U.left →ₗ[U.left] ℚ :=
  LinearMap.mk₂ U.left (fun m w => m * differentialEval w)
    (fun m n w => add_mul m n (differentialEval w))
    (fun p m w => by
      change (evaluate p * m) * differentialEval w = evaluate p * (m * differentialEval w)
      exact mul_assoc (evaluate p) m (differentialEval w))
    (fun m w z => by rw [map_add, mul_add])
    (fun p m w => by
      rw [map_smul]
      change m * (evaluate p * differentialEval w) = evaluate p * (m * differentialEval w)
      exact mul_left_comm m (evaluate p) (differentialEval w))
private abbrev Target := cotangentModule k B ℚ U
private def detector (z : Target) : ℚ := (TensorProduct.lift paired) (ULift.down z)
private abbrev wordTarget (p : P) : Target :=
  ULift.up ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left p)
private lemma detector_zero : detector (0 : Target) = 0 := by
  change (TensorProduct.lift paired) 0 = 0
  exact map_zero _
private lemma detector_D (p : P) :
    detector (wordTarget p) = evaluate (Polynomial.derivative p) := by
  change (TensorProduct.lift paired)
    ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left p) = _
  rw [TensorProduct.lift.tmul]
  change (1 : ℚ) * differentialEval (KaehlerDifferential.D k U.left p) = _
  rw [one_mul, differentialEval_D]
private lemma detector_T : detector (wordTarget T) = 1 := by
  rw [detector_D, Polynomial.derivative_X, map_one]
private lemma detector_square : detector (wordTarget (T ^ 2)) = 2 := by
  rw [detector_D, Polynomial.derivative_X_sq]
  simp [evaluate, evalT, evalB]

private lemma square_word : wordTarget (T ^ 2) = (2 : k) • wordTarget T := by
  have hcoeff : (T : U.left) • (1 : ℚ) = 1 := by
    change evaluate T * 1 = 1
    simp [evaluate, evalT, evalB]
  have hbalance : (1 : ℚ) ⊗ₜ[U.left] (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) =
      (1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T :=
    (TensorProduct.smul_tmul (R := U.left) (R' := U.left)
      T (1 : ℚ) (KaehlerDifferential.D k U.left T)).symm.trans
      (congrArg (fun m : ℚ => m ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) hcoeff)
  have hD : KaehlerDifferential.D k U.left (T ^ 2) =
      (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) +
      (@SMul.smul U.left (KaehlerDifferential k U.left) _ T
        (KaehlerDifferential.D k U.left T)) := by
    rw [pow_two]
    exact (KaehlerDifferential.D k U.left).leibniz T T
  have hraw : (1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left (T ^ 2) =
      ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) +
        ((1 : ℚ) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T) := by
    rw [hD, TensorProduct.tmul_add]
    simp only [hbalance]
  have hup : wordTarget (T ^ 2) = wordTarget T + wordTarget T := by
    apply ULift.ext
    exact hraw
  exact hup.trans ((two_smul k (wordTarget T)).symm)

private abbrev Native := (nativeGroundCoefficientFunctor k B ℚ).obj U
private abbrev e := nativeCoefficientLevelIso k B ℚ U
private abbrev nativeClass : Native :=
  (1 : ℚ) ⊗ₜ[B] ((1 : B) ⊗ₜ[U.left] KaehlerDifferential.D k U.left T)
private abbrev initial : Target := e.hom.hom nativeClass
private lemma initial_word : initial = wordTarget T :=
  nativeCoefficientLevelIso_one_D k B ℚ U 1 T
private lemma initial_value : detector initial = 1 :=
  (congrArg detector initial_word).trans detector_T

private abbrev nativeMap := (nativeGroundCoefficientFunctor k B ℚ).map f
private abbrev nativeRoute : Target := e.hom.hom (nativeMap.hom nativeClass)
private lemma native_route_word : nativeRoute = wordTarget (T ^ 2) := by
  have hN := nativeGroundCoefficientFunctor_map_D k B ℚ f (1 : ℚ) T
  have hE := nativeCoefficientLevelIso_one_D k B ℚ U (1 : ℚ) (f.left.hom T)
  exact (congrArg e.hom.hom hN).trans (hE.trans (congrArg wordTarget f_T))

example : ¬ Module.Flat B ℚ := coefficient_not_flat
example : (Polynomial.X : R) ≠ 1 := by
  intro h
  exact regularElement_ne_zero (sub_eq_zero.mpr h)
example : initial = wordTarget T := initial_word
example : detector initial = (1 : ℚ) := initial_value
example : e.inv.hom initial = nativeClass := by
  change e.inv.hom (e.hom.hom nativeClass) = nativeClass
  exact ModuleCat.inv_hom_apply e nativeClass
example : detector nativeRoute = (2 : ℚ) :=
  (congrArg detector native_route_word).trans detector_square
example : nativeRoute = (2 : k) • initial := by
  rw [native_route_word, square_word, initial_word]

end ProperCotangentNativeNonflatTests
