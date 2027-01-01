/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Kaehler.CoefficientRingSquare
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Actual coefficient differentials under an algebra isomorphism

The original algebra equivalence and actual augmentation triangle determine
the native coefficient-square maps in both directions. Their inverse laws
are proved on original differential tensors. All ground/source/target/coefficient
and variable universes remain independent.

The native polynomial differential basis is transported through this actual
coefficient equivalence to the original algebra.
No flatness or Small hypothesis is used.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe uk uP uQ uA uI

namespace KaehlerDifferential

variable (k : Type uk) [CommRing k]
  {P : Type uP} {Q : Type uQ} [CommRing P] [CommRing Q]
  [Algebra k P] [Algebra k Q]
  (A : Type uA) [CommRing A] [Algebra P A] [Algebra Q A]
  (e : P ≃ₐ[k] Q)
  (hA : algebraMap P A = (algebraMap Q A).comp e.toRingHom)

/-- The actual forward square, retaining the original coefficient A. -/
def algebraEquivForwardSquare : CoefficientRingSquare k k P Q A A where
  ground := RingHom.id k
  algebra := e.toRingHom
  coefficient := RingHom.id A
  ground_commutes := by ext r; exact e.commutes r
  augmentation_commutes := hA

/-- The inverse actual augmentation square follows from the original triangle. -/
def algebraEquivBackwardSquare : CoefficientRingSquare k k Q P A A where
  ground := RingHom.id k
  algebra := e.symm.toRingHom
  coefficient := RingHom.id A
  ground_commutes := by ext r; exact e.symm.commutes r
  augmentation_commutes := by
    ext q
    change algebraMap Q A q = algebraMap P A (e.symm q)
    have h := RingHom.congr_fun hA (e.symm q)
    change algebraMap P A (e.symm q) = algebraMap Q A (e (e.symm q)) at h
    exact (h.trans (congrArg (algebraMap Q A) (e.apply_symm_apply q))).symm

/-- The actual A-linear equivalence, constructed from the existing native square maps. -/
def coefficientEquivOfAlgEquiv : Coefficient k P A ≃ₗ[A] Coefficient k Q A :=
  { __ := coefficientMapOfRingSquare (algebraEquivForwardSquare k A e hA)
    invFun := coefficientMapOfRingSquare (algebraEquivBackwardSquare k A e hA)
    left_inv x := by
      letI : RingHomCompTriple (algebraEquivForwardSquare k A e hA).coefficient
          (algebraEquivBackwardSquare k A e hA).coefficient (RingHom.id A) := ⟨rfl⟩
      letI : Algebra k A := ((algebraMap P A).comp (algebraMap k P)).toAlgebra
      letI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' rfl
      have h : (coefficientMapOfRingSquare (algebraEquivBackwardSquare k A e hA)).comp
          (σ₁₃ := RingHom.id A)
          (coefficientMapOfRingSquare (algebraEquivForwardSquare k A e hA)) = LinearMap.id := by
        apply coefficient_hom_ext k P A
        intro p
        rw [LinearMap.comp_apply, coefficientMapOfRingSquare_tmul_D,
          coefficientMapOfRingSquare_tmul_D]
        simp only [algebraEquivForwardSquare, algebraEquivBackwardSquare, RingHom.id_apply,
          LinearMap.id_apply]
        change (1 : A) ⊗ₜ[P] D k P (e.symm (e p)) = (1 : A) ⊗ₜ[P] D k P p
        exact congrArg (fun p : P => (1 : A) ⊗ₜ[P] D k P p) (e.symm_apply_apply p)
      exact LinearMap.congr_fun h x
    right_inv y := by
      letI : RingHomCompTriple (algebraEquivBackwardSquare k A e hA).coefficient
          (algebraEquivForwardSquare k A e hA).coefficient (RingHom.id A) := ⟨rfl⟩
      letI : Algebra k A := ((algebraMap Q A).comp (algebraMap k Q)).toAlgebra
      letI : IsScalarTower k Q A := IsScalarTower.of_algebraMap_eq' rfl
      have h : (coefficientMapOfRingSquare (algebraEquivForwardSquare k A e hA)).comp
          (σ₁₃ := RingHom.id A)
          (coefficientMapOfRingSquare (algebraEquivBackwardSquare k A e hA)) = LinearMap.id := by
        apply coefficient_hom_ext k Q A
        intro q
        rw [LinearMap.comp_apply, coefficientMapOfRingSquare_tmul_D,
          coefficientMapOfRingSquare_tmul_D]
        simp only [algebraEquivForwardSquare, algebraEquivBackwardSquare, RingHom.id_apply,
          LinearMap.id_apply]
        change (1 : A) ⊗ₜ[Q] D k Q (e (e.symm q)) = (1 : A) ⊗ₜ[Q] D k Q q
        exact congrArg (fun q : Q => (1 : A) ⊗ₜ[Q] D k Q q) (e.apply_symm_apply q)
      exact LinearMap.congr_fun h y }

/-- The characteristic equivalence uses the original coefficient and algebra element. -/
theorem coefficientEquivOfAlgEquiv_tmul_D (a : A) (p : P) :
    coefficientEquivOfAlgEquiv k A e hA (a ⊗ₜ[P] D k P p) =
      a ⊗ₜ[Q] D k Q (e p) :=
  coefficientMapOfRingSquare_tmul_D (algebraEquivForwardSquare k A e hA) a p

/-- Native polynomial differential coordinates on the original algebra after its actual augmentation. -/
def polynomialCoefficientBasis {P : Type uP} [CommRing P] [Algebra k P]
    (A : Type uA) [CommRing A] [Algebra P A]
    (I : Type uI) (e : MvPolynomial I k ≃ₐ[k] P) :
    Module.Basis I A (Coefficient k P A) := by
  letI : Algebra (MvPolynomial I k) A := Algebra.compHom A e.toRingHom
  let b := (KaehlerDifferential.mvPolynomialBasis k I).baseChange A
  exact b.map (coefficientEquivOfAlgEquiv k A e rfl)

/-- Each actual polynomial basis vector is the original augmented differential tensor. -/
theorem polynomialCoefficientBasis_apply {P : Type uP} [CommRing P] [Algebra k P]
    (A : Type uA) [CommRing A] [Algebra P A]
    (I : Type uI) (e : MvPolynomial I k ≃ₐ[k] P) (i : I) :
    polynomialCoefficientBasis k A I e i = (1 : A) ⊗ₜ[P] D k P (e (MvPolynomial.X i)) := by
  letI : Algebra (MvPolynomial I k) A := Algebra.compHom A e.toRingHom
  rw [polynomialCoefficientBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, coefficientEquivOfAlgEquiv_tmul_D]

end KaehlerDifferential

end
