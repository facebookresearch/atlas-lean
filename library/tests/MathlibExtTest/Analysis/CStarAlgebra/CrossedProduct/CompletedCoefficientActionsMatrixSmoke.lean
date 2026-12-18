/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarIntegratedForm
import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.CompletedCoefficientActions
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Algebra.Group.PUnit
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Matrix coefficient actions on a nonzero completed core

The group has one element and counting Haar measure. The coefficient algebra
is the complex two-by-two matrix algebra with its stock operator norm. Its
defining representation supplies an actual C-star seminorm on the core.
The dense unit class is nonzero. Right multiplication distinguishes E₁₂E₂₁
from E₂₁E₁₂, and involution exchanges left and right actions with the complex
phase conjugated.
-/

noncomputable section

open MeasureTheory
open scoped CompactlySupported CStarAlgebra InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace MathlibExtTest.CompletedCoefficientActionsMatrix

private abbrev G := Unit
private abbrev A := Matrix (Fin 2) (Fin 2) ℂ
private abbrev H := EuclideanSpace ℂ (Fin 2)
private abbrev μ : Measure G := Measure.count

private instance countingHaar : μ.IsHaarMeasure := by
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior
    μ Set.univ isCompact_univ
  · simp
  · simp [μ]
  · simp [μ]

private def action : PointNormCStarAction G A where
  toMonoidHom := 1
  continuous_orbit a := by
    change Continuous (fun _ : G => a)
    exact continuous_const

private theorem action_apply (g : G) (a : A) : action g a = a := rfl

private def units : StronglyContinuousUnitaryRepresentation G H where
  toMonoidHom := 1
  continuous_orbit x := by
    change Continuous (fun _ : G => x)
    exact continuous_const

private def matrixRepresentation : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom.toNonUnitalStarAlgHom

private theorem matrixRepresentation_one : matrixRepresentation (1 : A) = 1 :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).map_one

private def representation : CovariantRepresentation action H where
  algebra := matrixRepresentation
  group := units
  covariance g a := by
    change (1 : H →L[ℂ] H) * matrixRepresentation a * star 1 =
      matrixRepresentation (action g a)
    rw [action_apply]
    simp

private abbrev Core := HaarTwistedCore.Carrier μ action

private def core (a : A) : Core :=
  HaarTwistedCore.fromCc μ action
    { toContinuousMap := ContinuousMap.const G a
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }

private theorem core_apply (a : A) (g : G) : core a g = a := rfl

private def integrated : Core →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  CovariantRepresentation.haarIntegratedHom μ representation

private theorem integrated_core (a : A) : integrated (core a) = matrixRepresentation a := by
  apply ContinuousLinearMap.ext
  intro ξ
  change CovariantRepresentation.haarIntegratedHom μ representation (core a) ξ = _
  rw [CovariantRepresentation.haarIntegratedHom_apply_vector]
  change (∫ _ : G, matrixRepresentation a ξ ∂Measure.count) = matrixRepresentation a ξ
  rw [MeasureTheory.integral_count]
  simp

private def p : CStarSeminorm Core where
  toSeminorm := (normSeminorm ℂ (H →L[ℂ] H)).comp (LinearMap.ofClass integrated)
  mul_le' x y := by
    change ‖integrated (x * y)‖ ≤ ‖integrated x‖ * ‖integrated y‖
    rw [map_mul]
    exact norm_mul_le _ _
  map_star' x := by
    change ‖integrated (star x)‖ = ‖integrated x‖
    rw [map_star]
    exact norm_star (integrated x)
  cstar_identity' x := by
    change ‖integrated (star x * x)‖ = ‖integrated x‖ ^ 2
    rw [map_mul, map_star]
    simpa only [pow_two] using (CStarRing.norm_star_mul_self (x := integrated x))

attribute [local instance] CStarSeminorm.nonUnitalCompletionCStarAlgebra

private def dense (a : A) : p.NonUnitalCompletion := p.toNonUnitalCompletion (core a)

private theorem class_eq_of_integrated_eq (f g : Core) (h : integrated f = integrated g) :
    p.toNonUnitalCompletion f = p.toNonUnitalCompletion g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (p.toNonUnitalCompletion_eq_zero_iff (f - g)).2
  change ‖integrated (f - g)‖ = 0
  rw [map_sub, h, sub_self, norm_zero]

private theorem dense_injective : Function.Injective dense := by
  intro a b h
  have hzero : p.toNonUnitalCompletion (core a - core b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  have hn := (p.toNonUnitalCompletion_eq_zero_iff (core a - core b)).1 hzero
  change ‖integrated (core a - core b)‖ = 0 at hn
  rw [map_sub, integrated_core, integrated_core] at hn
  have hm : matrixRepresentation a = matrixRepresentation b :=
    sub_eq_zero.mp (norm_eq_zero.mp hn)
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective hm

private theorem dense_star (a : A) : star (dense a) = dense (star a) := by
  change star (p.toNonUnitalCompletion (core a)) = p.toNonUnitalCompletion (core (star a))
  rw [← map_star]
  apply class_eq_of_integrated_eq
  rw [map_star, integrated_core, integrated_core, ← map_star]

private theorem left_core (a b : A) :
    HaarTwistedCore.coefficientLeft μ action a (core b) = core (a * b) := by
  apply HaarTwistedCore.ext μ action
  intro g
  simp only [HaarTwistedCore.coefficientLeft_apply, core_apply]

private theorem right_core (a b : A) :
    HaarTwistedCore.coefficientRight μ action a (core b) = core (b * a) := by
  apply HaarTwistedCore.ext μ action
  intro g
  simp only [HaarTwistedCore.coefficientRight_apply, core_apply, action_apply]

private theorem left_dense (a b : A) :
    HaarTwistedCore.coefficientLeftCompletion μ action p a (dense b) = dense (a * b) := by
  simpa only [dense, left_core] using
    HaarTwistedCore.coefficientLeftCompletion_apply μ action p a (core b)

private theorem right_dense (a b : A) :
    HaarTwistedCore.coefficientRightCompletion μ action p a (dense b) = dense (b * a) := by
  simpa only [dense, right_core] using
    HaarTwistedCore.coefficientRightCompletion_apply μ action p a (core b)

private def e12 : A := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def e21 : A := fun i j => if i = 1 ∧ j = 0 then 1 else 0
private def e11 : A := fun i j => if i = 0 ∧ j = 0 then 1 else 0
private def e22 : A := fun i j => if i = 1 ∧ j = 1 then 1 else 0

private theorem e12_mul_e21 : e12 * e21 = e11 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e12, e21, e11, Matrix.mul_apply]

private theorem e21_mul_e12 : e21 * e12 = e22 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e12, e21, e22, Matrix.mul_apply]

private theorem e12_star : star e12 = e21 := by
  ext i j
  change star (e12 j i) = e21 i j
  fin_cases i <;> fin_cases j <;> simp [e12, e21]

private theorem e21_star : star e21 = e12 := by
  rw [← e12_star, star_star]

private theorem phase_star : star (Complex.I • e12) = (-Complex.I) • e21 := by
  simp only [star_smul, e12_star, Complex.star_def, Complex.conj_I]

private theorem diagonal_classes_distinct : dense e11 ≠ dense e22 := by
  intro h
  have hm := dense_injective h
  have h00 := congrArg (fun M : A => M 0 0) hm
  norm_num [e11, e22] at h00

example : ‖dense (1 : A)‖ = 1 := by
  rw [dense, CStarSeminorm.norm_toNonUnitalCompletion]
  change ‖integrated (core (1 : A))‖ = 1
  rw [integrated_core, matrixRepresentation_one]
  exact norm_one

example :
    HaarTwistedCore.coefficientRightCompletion μ action p (e12 * e21) (dense 1) = dense e11 ∧
    (HaarTwistedCore.coefficientRightCompletion μ action p e21).comp
        (HaarTwistedCore.coefficientRightCompletion μ action p e12) (dense 1) = dense e11 ∧
    (HaarTwistedCore.coefficientRightCompletion μ action p e12).comp
        (HaarTwistedCore.coefficientRightCompletion μ action p e21) (dense 1) = dense e22 ∧
    dense e11 ≠ dense e22 := by
  have product :
      HaarTwistedCore.coefficientRightCompletion μ action p (e12 * e21) (dense 1) =
        dense e11 := by rw [right_dense, one_mul, e12_mul_e21]
  refine ⟨product, ?_, ?_, diagonal_classes_distinct⟩
  · rw [← HaarTwistedCore.coefficientRightCompletion_mul]
    exact product
  · rw [ContinuousLinearMap.comp_apply, right_dense, right_dense, one_mul, e21_mul_e12]

example :
    (HaarTwistedCore.coefficientLeftCompletion μ action p e12).comp
        (HaarTwistedCore.coefficientLeftCompletion μ action p e21) (dense 1) = dense e11 := by
  rw [← HaarTwistedCore.coefficientLeftCompletion_mul, left_dense, mul_one, e12_mul_e21]

example :
    star (HaarTwistedCore.coefficientLeftCompletion μ action p (Complex.I • e12) (dense e21)) =
      HaarTwistedCore.coefficientRightCompletion μ action p (star (Complex.I • e12))
        (star (dense e21)) ∧
    star (HaarTwistedCore.coefficientLeftCompletion μ action p (Complex.I • e12) (dense e21)) =
      dense ((-Complex.I) • e11) ∧
    star (HaarTwistedCore.coefficientRightCompletion μ action p (Complex.I • e12) (dense e21)) =
      HaarTwistedCore.coefficientLeftCompletion μ action p (star (Complex.I • e12))
        (star (dense e21)) ∧
    star (HaarTwistedCore.coefficientRightCompletion μ action p (Complex.I • e12) (dense e21)) =
      dense ((-Complex.I) • e22) := by
  refine ⟨HaarTwistedCore.star_coefficientLeftCompletion μ action p _ _, ?_,
    HaarTwistedCore.star_coefficientRightCompletion μ action p _ _, ?_⟩
  · rw [HaarTwistedCore.star_coefficientLeftCompletion, phase_star, dense_star, e21_star,
      right_dense, mul_smul_comm, e12_mul_e21]
  · rw [HaarTwistedCore.star_coefficientRightCompletion, phase_star, dense_star, e21_star,
      left_dense, smul_mul_assoc, e21_mul_e12]

end MathlibExtTest.CompletedCoefficientActionsMatrix
