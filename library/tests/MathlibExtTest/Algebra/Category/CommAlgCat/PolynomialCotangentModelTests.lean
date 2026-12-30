/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.CommAlgCat.CotangentHomology
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# A polynomial cotangent model over ZMod 6

The augmentation k[X]→k sends X to1, and X↦X² preserves it. Evaluation at1 after the
formal derivative constructs a coefficient derivation. Its cotangent linear map detects
1⊗dX as1 and its actual image as2≠0, although3 kills that image.

The polynomial comonad also distinguishes its two degree-one faces on the outer variable
indexed by (X_X)²: their images are (X_X)² and X_(X²). Both augment to X². A free-polynomial
evaluation sends those two images to4 and2. The cotangent simplicial face-zero formula
recovers twice the differential of the original variable.

The native normalized-chain projection selects the degree-zero generator,
whose normalization comparison has detector value one. A nonzero simplicial
degeneracy in degree one is killed by the inverse normalization comparison.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite CommAlgCat
open scoped TensorProduct

namespace PolynomialCotangentModelTests

private abbrev k := ZMod 6
private abbrev P := Polynomial k
private abbrev A : CommAlgCat.{0} k := CommAlgCat.of k k
private abbrev B : CommAlgCat.{0} k := CommAlgCat.of k P
private abbrev augment : P →ₐ[k] k := Polynomial.aeval (1 : k)
private abbrev square : P →ₐ[k] P := Polynomial.aeval ((Polynomial.X : P) ^ 2)
private lemma augment_square : augment.comp square = augment := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, square, Polynomial.aeval_X, map_pow, one_pow]
private abbrev Q : Over A := Over.mk (CommAlgCat.ofHom augment)
private def f : Q ⟶ Q := Over.homMk (CommAlgCat.ofHom square) (by
  apply CommAlgCat.hom_ext
  exact augment_square)
private abbrev M : ModuleCat.{0} A := ModuleCat.of A A

private def evalOneDerivation : CotangentDerivations k A Q M :=
  letI : Module Q.left M := Module.compHom M Q.hom.hom.toRingHom
  letI : Module k M := Module.compHom M (algebraMap k A)
  { toLinearMap := augment.toLinearMap.comp Polynomial.derivative
    map_one_eq_zero' := by
      have hd : Polynomial.derivative (1 : P) = 0 := Polynomial.derivative_one
      have hz : augment.toLinearMap (0 : P) = 0 := map_zero augment.toLinearMap
      exact (congrArg augment.toLinearMap hd).trans hz
    leibniz' p q := by
      change augment (Polynomial.derivative (p * q)) =
        augment p * augment (Polynomial.derivative q) +
          augment q * augment (Polynomial.derivative p)
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
      ring }
private def detector : cotangent k A Q →ₗ[A] M :=
  (cotangentHomEquivDerivation k A Q M).symm evalOneDerivation
private lemma derivation_value (p : P) :
    cotangentDerivationValue k A Q M evalOneDerivation p = augment (Polynomial.derivative p) := by
  dsimp only [cotangentDerivationValue, evalOneDerivation]
  rfl
private lemma detector_tensor (p : P) :
    detector (cotangentTensor k A Q 1 p) = augment (Polynomial.derivative p) := by
  have h := cotangentHomEquivDerivation_apply k A Q M detector p
  have hD : cotangentHomEquivDerivation k A Q M detector = evalOneDerivation := by
    unfold detector
    exact (cotangentHomEquivDerivation k A Q M).apply_symm_apply evalOneDerivation
  rw [hD] at h
  exact h.symm.trans (derivation_value p)

private lemma square_tensor (R : Over A) (p : R.left) (hp : R.hom.hom p = 1) :
    cotangentTensor k A R 1 (p ^ 2) = (2 : k) • cotangentTensor k A R 1 p := by
  letI := cotangentAlgebra k A R
  let := cotangentScalarTower k A R
  have hcoeff : p • (1 : A) = 1 := by
    change R.hom.hom p * 1 = 1
    exact (mul_one _).trans hp
  have hbalance : (1 : A) ⊗ₜ[R.left]
      (p • KaehlerDifferential.D k R.left p) = cotangentTensor k A R 1 p :=
    (TensorProduct.smul_tmul p (1 : A) (KaehlerDifferential.D k R.left p)).symm.trans
      (congrArg (fun a : A => a ⊗ₜ[R.left] KaehlerDifferential.D k R.left p) hcoeff)
  have hD : KaehlerDifferential.D k R.left (p ^ 2) =
      p • KaehlerDifferential.D k R.left p + p • KaehlerDifferential.D k R.left p := by
    rw [pow_two]
    exact (KaehlerDifferential.D k R.left).leibniz p p
  change (1 : A) ⊗ₜ[R.left] KaehlerDifferential.D k R.left (p ^ 2) = _
  rw [hD, TensorProduct.tmul_add]
  simp only [hbalance]
  exact (two_smul A (cotangentTensor k A R 1 p)).symm

private abbrev dx := cotangentTensor k A Q 1 (Polynomial.X : P)
private abbrev image := (cotangentMap k A f).hom dx
private lemma image_eq_two : image = (2 : k) • dx := by
  have hf : f.left.hom (Polynomial.X : P) = (Polynomial.X : P) ^ 2 :=
    Polynomial.aeval_X _
  exact (cotangentMap_tensor k A f 1 (Polynomial.X : P)).trans
    ((congrArg (cotangentTensor k A Q 1) hf).trans
      (square_tensor Q (Polynomial.X : P) (Polynomial.aeval_X _)))
private lemma detector_dx : detector dx = (1 : k) := by
  rw [detector_tensor, Polynomial.derivative_X, map_one]
private lemma detector_image : detector image = (2 : k) := by
  rw [image_eq_two, map_smul, detector_dx]
  exact mul_one _

private abbrev res := polynomialResolution.{0, 0} k B
private abbrev g0 : MvPolynomial P k :=
  polynomialResolutionGenerator.{0, 0} k B 0 (Polynomial.X : P)
private abbrev u : MvPolynomial P k := g0 ^ 2
private abbrev g1 : MvPolynomial (MvPolynomial P k) k :=
  polynomialResolutionGenerator.{0, 0} k B 1 u
private abbrev g0square : MvPolynomial P k :=
  polynomialResolutionGenerator.{0, 0} k B 0 ((Polynomial.X : P) ^ 2)
private lemma face_zero :
    (res.left.map (SimplexCategory.δ (0 : Fin 2)).op).hom g1 = u :=
  polynomialResolution_face_zero_generator.{0, 0} k B 0 u
private lemma face_one :
    (res.left.map (SimplexCategory.δ (1 : Fin 2)).op).hom g1 = g0square := by
  have h := polynomialResolution_face_succ_generator.{0, 0} k B (0 : Fin 1) u
  change (res.left.map (SimplexCategory.δ (1 : Fin 2)).op).hom g1 =
    polynomialResolutionGenerator k B 0 (((polynomialComonad k).ε.app B).hom u) at h
  have hu : ((polynomialComonad k).ε.app B).hom u = (Polynomial.X : P) ^ 2 := by
    let ε : MvPolynomial P k →ₐ[k] P := ((polynomialComonad k).ε.app B).hom
    have hx : ε g0 = (Polynomial.X : P) :=
      (congrArg ε (polynomialResolutionGenerator_zero k B (Polynomial.X : P))).trans
        (polynomialComonad_counit_X k B (Polynomial.X : P))
    exact (map_pow ε g0 2).trans (congrArg (fun p : P => p ^ 2) hx)
  exact h.trans (congrArg (polynomialResolutionGenerator k B 0) hu)
private abbrev freeEval : MvPolynomial P k →ₐ[k] k := MvPolynomial.aeval (fun _ : P => (2 : k))
private lemma distinct_faces : u ≠ g0square := by
  intro h
  have hEval : freeEval g0 = (2 : k) :=
    (congrArg freeEval (polynomialResolutionGenerator_zero k B (Polynomial.X : P))).trans
      (MvPolynomial.aeval_X _ _)
  have hL : freeEval u = (4 : k) :=
    (map_pow freeEval g0 2).trans
      ((congrArg (fun a : k => a ^ 2) hEval).trans (by decide : (2 : k) ^ 2 = 4))
  have hR : freeEval g0square = (2 : k) :=
    (congrArg freeEval
      (polynomialResolutionGenerator_zero k B ((Polynomial.X : P) ^ 2))).trans
        (MvPolynomial.aeval_X _ _)
  have hv := congrArg freeEval h
  exact (by decide : (4 : k) ≠ 2) (hL.symm.trans (hv.trans hR))

private abbrev R := (polynomialResolutionOverFunctor.{0, 0} k A).obj Q
private abbrev R0 : Over A := Over.mk (R.hom.app (op (SimplexCategory.mk 0)))
private abbrev R1 : Over A := Over.mk (R.hom.app (op (SimplexCategory.mk 1)))
private abbrev CS := (cotangentSimplicialFunctor.{0, 0} k A).obj R
private lemma g0_augmentation : R0.hom.hom g0 = (1 : k) := by
  change augment ((res.hom.app (op (SimplexCategory.mk 0))).hom g0) = 1
  rw [polynomialResolution_augmentation_zero_generator]
  exact Polynomial.aeval_X _

example : f.left.hom (Polynomial.X : P) = (Polynomial.X : P) ^ 2 := Polynomial.aeval_X _
example : detector dx = (1 : k) := detector_dx
example : image = (2 : k) • dx := image_eq_two
example : detector image = (2 : k) := detector_image
example : image ≠ 0 := by
  intro h
  have hv := congrArg detector h
  rw [detector_image, map_zero] at hv
  exact (by decide : (2 : k) ≠ 0) hv
example : (3 : k) • image = 0 := by
  rw [image_eq_two, smul_smul, show (3 : k) * 2 = 0 from by decide, zero_smul]

example : g0 = (MvPolynomial.X (Polynomial.X : P) : MvPolynomial P k) :=
  polynomialResolutionGenerator_zero k B (Polynomial.X : P)
example : g1 = MvPolynomial.X u := polynomialResolutionGenerator_one k B u
example : ((polynomialComonad k).map f.left).hom (MvPolynomial.X (Polynomial.X : P)) =
    (MvPolynomial.X ((Polynomial.X : P) ^ 2) : MvPolynomial P k) := by
  rw [polynomialComonad_map_X]
  exact congrArg MvPolynomial.X (Polynomial.aeval_X _)
example : (res.left.map (SimplexCategory.δ (0 : Fin 2)).op).hom g1 = u := face_zero
example : (res.left.map (SimplexCategory.δ (1 : Fin 2)).op).hom g1 = g0square := face_one
example : (res.left.map (SimplexCategory.δ (0 : Fin 2)).op).hom g1 ≠
    (res.left.map (SimplexCategory.δ (1 : Fin 2)).op).hom g1 := by
  rw [face_zero, face_one]
  exact distinct_faces
example : augment ((res.hom.app (op (SimplexCategory.mk 0))).hom g0) = (1 : k) :=
  g0_augmentation
example : (CS.map (SimplexCategory.δ (0 : Fin 2)).op).hom
    (cotangentTensor k A R1 1 g1) = (2 : k) • cotangentTensor k A R0 1 g0 := by
  have hface : (R.left.map (SimplexCategory.δ (0 : Fin 2)).op).hom g1 = u := by
    change (res.left.map (SimplexCategory.δ (0 : Fin 2)).op).hom g1 = u
    exact face_zero
  have hmap := cotangentSimplicial_map_tensor k A R
    (SimplexCategory.δ (0 : Fin 2)).op 1 g1
  exact hmap.trans
    ((congrArg (cotangentTensor k A R0 1) hface).trans
      (square_tensor R0 g0 g0_augmentation))

open AlgebraicTopology
open scoped Simplicial

private def augmentationZero : R0 ⟶ Q :=
  Over.homMk (res.hom.app (op ⦋0⦌)) (by rfl)

private def degreeZeroDetector : CS.obj (op ⦋0⦌) →ₗ[A] M :=
  detector.comp (cotangentMap k A augmentationZero).hom

private def rawDegreeZero : CS.obj (op ⦋0⦌) := cotangentTensor k A R0 1 g0

private lemma rawDegreeZero_value : degreeZeroDetector rawDegreeZero = (1 : k) := by
  have hg : augmentationZero.left.hom g0 = (Polynomial.X : P) :=
    polynomialResolution_augmentation_zero_generator.{0, 0} k B (Polynomial.X : P)
  have ht : (cotangentMap k A augmentationZero).hom rawDegreeZero = dx :=
    (cotangentMap_tensor k A augmentationZero 1 g0).trans
      (congrArg (cotangentTensor k A Q 1) hg)
  exact (congrArg detector ht).trans detector_dx

private abbrev normalized := (polynomialCotangentChainFunctor.{0, 0} k A).obj Q
private abbrev normalization := polynomialCotangentNormalizationHomotopyEquiv.{0, 0} k A Q

private def normalizedDegreeZero : normalized.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex CS).f 0).hom rawDegreeZero

private lemma normalization_degreeZero :
    (normalization.hom.f 0).hom normalizedDegreeZero = rawDegreeZero := by
  have h := HomologicalComplex.congr_hom
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap CS) 0
  have hv := ConcreteCategory.congr_hom h rawDegreeZero
  rw [DoldKan.PInfty_f_0] at hv
  exact hv

private lemma normalizedDegreeZero_value :
    degreeZeroDetector ((normalization.hom.f 0).hom normalizedDegreeZero) = (1 : k) := by
  rw [normalization_degreeZero]
  exact rawDegreeZero_value

private lemma normalizedDegreeZero_nonzero : normalizedDegreeZero ≠ 0 := by
  intro h
  have hmap : (normalization.hom.f 0).hom normalizedDegreeZero = 0 :=
    (congrArg (fun x : normalized.X 0 => (normalization.hom.f 0).hom x) h).trans
      (normalization.hom.f 0).hom.map_zero
  have hvalue : degreeZeroDetector ((normalization.hom.f 0).hom normalizedDegreeZero) = 0 :=
    (congrArg (fun x : CS.obj (op ⦋0⦌) => degreeZeroDetector x) hmap).trans
      degreeZeroDetector.map_zero
  exact (by decide : (0 : k) ≠ 1) (hvalue.symm.trans normalizedDegreeZero_value)

private def degenerateDegreeOne : CS.obj (op ⦋1⦌) :=
  (CS.σ (0 : Fin 1)).hom rawDegreeZero

private lemma degenerateDegreeOne_nonzero : degenerateDegreeOne ≠ 0 := by
  have h : CS.σ (0 : Fin 1) ≫ CS.δ (0 : Fin 2) = 𝟙 (CS.obj (op ⦋0⦌)) :=
    SimplicialObject.δ_comp_σ_self' (X := CS) (n := 0) (i := (0 : Fin 1))
      (j := (0 : Fin 2)) (by decide)
  have hv := ConcreteCategory.congr_hom h rawDegreeZero
  change (CS.δ (0 : Fin 2)).hom degenerateDegreeOne = rawDegreeZero at hv
  intro hz
  have hmap : (CS.δ (0 : Fin 2)).hom degenerateDegreeOne = 0 :=
    (congrArg (fun x : CS.obj (op ⦋1⦌) => (CS.δ (0 : Fin 2)).hom x) hz).trans
      (CS.δ (0 : Fin 2)).hom.map_zero
  have hvalue : degreeZeroDetector rawDegreeZero = 0 :=
    (congrArg (fun x : CS.obj (op ⦋0⦌) => degreeZeroDetector x) (hv.symm.trans hmap)).trans
      degreeZeroDetector.map_zero
  exact (by decide : (0 : k) ≠ 1) (hvalue.symm.trans rawDegreeZero_value)

private lemma normalization_degenerateDegreeOne :
    (normalization.inv.f 1).hom degenerateDegreeOne = 0 := by
  let σ : CS.obj (op ⦋0⦌) ⟶ CS.obj (op ⦋1⦌) := CS.σ (0 : Fin 1)
  let p : CS.obj (op ⦋1⦌) ⟶ normalized.X 1 := normalization.inv.f 1
  let j : normalized.X 1 ⟶ CS.obj (op ⦋1⦌) := (inclusionOfMooreComplexMap CS).f 1
  let e : CS.obj (op ⦋1⦌) ⟶ CS.obj (op ⦋1⦌) := (DoldKan.PInfty (X := CS)).f 1
  haveI : Mono j := by
    change Mono (NormalizedMooreComplex.objX CS 1).arrow
    infer_instance
  have hcomp : p ≫ j = e :=
    HomologicalComplex.congr_hom
      (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap CS) 1
  have hσ : σ ≫ e = 0 := DoldKan.σ_comp_PInfty CS (n := 0) (0 : Fin 1)
  have hpost : σ ≫ (p ≫ j) = σ ≫ e :=
    congrArg (fun f : CS.obj (op ⦋1⦌) ⟶ CS.obj (op ⦋1⦌) => σ ≫ f) hcomp
  have hleft : (σ ≫ p) ≫ j = 0 :=
    (Category.assoc σ p j).trans (hpost.trans hσ)
  have hright : (0 : CS.obj (op ⦋0⦌) ⟶ normalized.X 1) ≫ j = 0 := CategoryTheory.Limits.zero_comp
  have hzero : σ ≫ p = 0 := (cancel_mono j).mp (hleft.trans hright.symm)
  exact congrArg (fun f : CS.obj (op ⦋0⦌) ⟶ normalized.X 1 => f.hom rawDegreeZero) hzero

example : degreeZeroDetector ((normalization.hom.f 0).hom normalizedDegreeZero) = (1 : k) ∧
    normalizedDegreeZero ≠ 0 :=
  ⟨normalizedDegreeZero_value, normalizedDegreeZero_nonzero⟩

example : degenerateDegreeOne ≠ 0 ∧
    (normalization.inv.f 1).hom degenerateDegreeOne = 0 :=
  ⟨degenerateDegreeOne_nonzero, normalization_degenerateDegreeOne⟩

end PolynomialCotangentModelTests
