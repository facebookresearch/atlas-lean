/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall

/-!
# Fourier transforms under an invertible linear change of variables

Angular-frequency Fourier integrals on `ℝⁿ` and their behaviour under precomposition
with an invertible real linear map, with the determinant scaling and the adjoint action
on frequencies.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

namespace MathlibExt.Analysis.FourierTransformLinearChangeWanted

/-- Angular-frequency Fourier integral on `ℝⁿ`: `(F_sgn f)(ξ) = (2π)^(-n/2) ∫ exp(sgn·⟪x, ξ⟫·I) f(x)
dx`
with Lebesgue measure. `sgn = -1` is the forward transform and `sgn = 1` the inverse transform. -/
noncomputable def fourierAngular (n : ℕ) (sgn : ℝ) (f : Rn n → ℂ) (ξ : Rn n) : ℂ :=
  ((Real.rpow (2 * Real.pi) (-(n : ℝ) / 2) : ℝ) : ℂ) *
    ∫ x, Complex.exp (↑(sgn * ⟪x, ξ⟫_ℝ) * Complex.I) * f x ∂(volume : Measure (Rn n))

/-- **Fourier transforms under an invertible linear change of variables.** Let `f : ℝⁿ → ℂ` be
integrable for Lebesgue measure and `T : ℝⁿ ≃ₗ[ℝ] ℝⁿ` an invertible real linear map. For either
sign (`sgn = 1` or `sgn = -1`, with `-1` the forward transform and `1` the inverse transform) and
every `ξ ∈ ℝⁿ`, `(F_sgn (f ∘ T))(ξ) = (|det T|⁻¹ : ℂ) * (F_sgn f)((T⁻¹)∗ ξ)`, where `(T⁻¹)∗` is the
adjoint of the inverse map for the Euclidean inner product.

Source: B. K. Driver, Analysis Tools with Applications, Part I, UCSD lecture notes, June 9, 2003,
Ch. 32, Notation 32.1 (p. 683); §32.1, Def. 32.2, (32.2)–(32.3), Thm. 32.3(5) (p. 684); linear
substitution in the proof (p. 685). -/
public theorem_wanted fourierAngular_comp_linearEquiv (n : ℕ) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (f : Rn n → ℂ) (T : Rn n ≃ₗ[ℝ] Rn n)
    (hf : Integrable f volume) (ξ : Rn n) :
    fourierAngular n sgn (f ∘ T) ξ =
      ((|LinearMap.det T.toLinearMap|⁻¹ : ℝ) : ℂ) *
        fourierAngular n sgn f
          ((ContinuousLinearMap.adjoint T.symm.toContinuousLinearEquiv.toContinuousLinearMap) ξ)

end MathlibExt.Analysis.FourierTransformLinearChangeWanted
