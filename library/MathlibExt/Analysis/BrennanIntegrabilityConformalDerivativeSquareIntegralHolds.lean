/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BrennanIntegrabilityDefs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# The derivative-square area integral of a conformal map onto the disk

This module proves
`MathlibExt.Analysis.BrennanIntegrabilityWanted.conformalDerivativeSquareIntegral_holds`:
for a conformal map `phi` of an admissible domain `Omega` onto the open unit disk,
`∫_Omega |phi'(z)|^2 dA(z) = pi`. The proof applies the Jacobian change-of-variables formula
`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`: the real Jacobian determinant of a
holomorphic map is `‖phi' z‖ ^ 2`, and the image of `Omega` is the unit disk, of area `pi`.
-/

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

section Helpers

/-- The real determinant of complex multiplication by `c` is `‖c‖ ^ 2`. -/
private lemma det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

end Helpers

/--
The statement that, for every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary
points in the extended complex plane and every conformal map `phi` of `Omega` onto the unit disk,
`derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi`
(`conformalDerivativeSquareIntegral`).
-/
public theorem conformalDerivativeSquareIntegral_holds : conformalDerivativeSquareIntegral
    := by
  rintro Omega phi ⟨⟨hOpen, -, -⟩, hBij, hDiff⟩
  have hDer : ∀ z ∈ Omega, HasFDerivWithinAt phi
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv phi z)).restrictScalars ℝ) Omega z :=
    fun z hz => ((hDiff z hz).1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hCov := lintegral_abs_det_fderiv_eq_addHaar_image volume hOpen.measurableSet hDer
    hBij.injOn
  rw [hBij.image_eq, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul] at hCov
  unfold derivativePowerIntegral
  rw [ENNReal.ofReal, ← NNReal.coe_real_pi, Real.toNNReal_coe, ← hCov]
  refine setLIntegral_congr_fun hOpen.measurableSet fun z _ => ?_
  rw [det_toSpanSingleton_restrictScalars, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two]
  rfl

end MathlibExt.Analysis.BrennanIntegrabilityWanted
