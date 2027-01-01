/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.EnvelopingDiagonal
import Mathlib.Algebra.Algebra.Equiv
meta import Mathlib.Tactic.NormNum

/-!
# Integral values of the one-variable polynomial diagonal

In ℤ[X] ⊗ ℤ[X]ᵐᵒᵖ the raw difference X⊗1−1⊗op(X) is detected as 1 by independent
left-at-one/right-at-zero evaluations. The actual diagonal coordinates send it to the outer
variable, while diagonal multiplication kills it and remains nonzero on each tensor factor.
-/

noncomputable section
open scoped TensorProduct

namespace MathlibExtTest.EnvelopingDiagonalIntegral

private abbrev I := Fin 1
private abbrev A := MvPolynomial I ℤ
private abbrev E := MvPolynomial.PolynomialEnveloping ℤ I
private abbrev D := MvPolynomial.DiagonalPolynomial ℤ I
private def left : E := (MvPolynomial.X (0 : I) : A) ⊗ₜ[ℤ] MulOpposite.op (1 : A)
private def right : E := (1 : A) ⊗ₜ[ℤ] MulOpposite.op (MvPolynomial.X (0 : I) : A)
private def rawDifference : E := left - right
private def coordinates := MvPolynomial.envelopingDiagonalCoordinates ℤ I
private def multiplication := MvPolynomial.diagonalMultiplication ℤ I
private def atOne : A →ₐ[ℤ] ℤ := MvPolynomial.aeval (fun _ : I => (1 : ℤ))
private def atZero : A →ₐ[ℤ] ℤ := MvPolynomial.aeval (fun _ : I => (0 : ℤ))
private def rightReader : Aᵐᵒᵖ →ₗ[ℤ] ℤ :=
  atZero.toLinearMap.comp (AlgEquiv.toOpposite ℤ A).symm.toLinearMap
private def detector : E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map atOne.toLinearMap rightReader)

private lemma detector_tmul (a b : A) :
    detector (a ⊗ₜ[ℤ] MulOpposite.op b) = atOne a * atZero b := by
  let readout := (TensorProduct.lid ℤ ℤ).toLinearMap
  change readout (TensorProduct.map atOne.toLinearMap rightReader
    (a ⊗ₜ[ℤ] MulOpposite.op b)) = atOne a * atZero b
  have h := congrArg (fun t : ℤ ⊗[ℤ] ℤ => readout t)
    (TensorProduct.map_tmul atOne.toLinearMap rightReader a (MulOpposite.op b))
  change readout (TensorProduct.map atOne.toLinearMap rightReader
    (a ⊗ₜ[ℤ] MulOpposite.op b)) = readout (atOne a ⊗ₜ[ℤ] atZero b) at h
  exact h.trans ((TensorProduct.lid_tmul (atZero b) (atOne a)).trans
    (smul_eq_mul (atOne a) (atZero b)))

private lemma detected_difference : detector rawDifference = 1 := by
  rw [rawDifference, detector.map_sub]
  change detector ((MvPolynomial.X (0 : I) : A) ⊗ₜ[ℤ] MulOpposite.op (1 : A)) -
    detector ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (MvPolynomial.X (0 : I) : A)) = 1
  rw [detector_tmul, detector_tmul]
  simp [atOne, atZero]

private lemma raw_eq_named :
    rawDifference = MvPolynomial.diagonalDifference ℤ I (0 : I) := rfl

private lemma coordinates_difference : coordinates rawDifference = (MvPolynomial.X (0 : I) : D) :=
  MvPolynomial.envelopingDiagonalCoordinates_difference ℤ I (0 : I)

private def outerAtOne : D →ₐ[A] A := MvPolynomial.aeval (fun _ : I => (1 : A))
private def outerReader : D →ₗ[ℤ] ℤ :=
  atOne.toLinearMap.comp (outerAtOne.toLinearMap.restrictScalars ℤ)

private lemma outer_variable_value : outerReader (MvPolynomial.X (0 : I) : D) = 1 := by
  change atOne (outerAtOne (MvPolynomial.X (0 : I) : D)) = 1
  simp [outerAtOne]

example : detector rawDifference = 1 ∧ detector (right - left) = -1 := by
  refine ⟨detected_difference, ?_⟩
  have h : right - left = -rawDifference := by simp [rawDifference, neg_sub]
  rw [h, detector.map_neg, detected_difference]

example : rawDifference ≠ 0 := by
  intro h
  have hv := detected_difference
  rw [h, detector.map_zero] at hv
  norm_num at hv

example : coordinates left = (MvPolynomial.X (0 : I) : D) +
      MvPolynomial.C (MvPolynomial.X (0 : I) : A) ∧
    coordinates right = MvPolynomial.C (MvPolynomial.X (0 : I) : A) :=
  ⟨MvPolynomial.envelopingDiagonalCoordinates_left_X ℤ I (0 : I),
    MvPolynomial.envelopingDiagonalCoordinates_right_X ℤ I (0 : I)⟩

example : coordinates rawDifference = (MvPolynomial.X (0 : I) : D) ∧
    outerReader (coordinates rawDifference) = 1 ∧ coordinates rawDifference ≠ 0 := by
  have hv : outerReader (coordinates rawDifference) = 1 := by
    rw [coordinates_difference, outer_variable_value]
  refine ⟨coordinates_difference, hv, ?_⟩
  intro h
  rw [h, outerReader.map_zero] at hv
  norm_num at hv

example : multiplication rawDifference = 0 ∧ multiplication left =
    (MvPolynomial.X (0 : I) : A) ∧ multiplication right = (MvPolynomial.X (0 : I) : A) := by
  refine ⟨?_, ?_, ?_⟩
  · change MvPolynomial.diagonalMultiplication ℤ I rawDifference = 0
    rw [raw_eq_named, MvPolynomial.diagonalMultiplication_difference]
  · change MvPolynomial.diagonalMultiplication ℤ I
      ((MvPolynomial.X (0 : I) : A) ⊗ₜ[ℤ] MulOpposite.op (1 : A)) = _
    rw [MvPolynomial.diagonalMultiplication_tmul, mul_one]
  · change MvPolynomial.diagonalMultiplication ℤ I
      ((1 : A) ⊗ₜ[ℤ] MulOpposite.op (MvPolynomial.X (0 : I) : A)) = _
    rw [MvPolynomial.diagonalMultiplication_tmul, one_mul]

example : multiplication left ≠ 0 := by
  intro h
  have hv : atOne (multiplication left) = atOne (0 : A) := congrArg atOne h
  change atOne (MvPolynomial.diagonalMultiplication ℤ I
    ((MvPolynomial.X (0 : I) : A) ⊗ₜ[ℤ] MulOpposite.op (1 : A))) = atOne (0 : A) at hv
  rw [MvPolynomial.diagonalMultiplication_tmul, mul_one] at hv
  have hx : atOne (MvPolynomial.X (0 : I) : A) = 1 := by simp [atOne]
  have hz : atOne (0 : A) = (0 : ℤ) :=
    show atOne.toRingHom 0 = 0 from atOne.map_zero
  exact one_ne_zero (hx.symm.trans (hv.trans hz))

example : coordinates.symm (MvPolynomial.X (0 : I) : D) = rawDifference := by
  change (MvPolynomial.envelopingDiagonalCoordinates ℤ I).symm
    (MvPolynomial.X (0 : I) : D) = rawDifference
  rw [MvPolynomial.envelopingDiagonalCoordinates_symm_X, raw_eq_named]

end MathlibExtTest.EnvelopingDiagonalIntegral
