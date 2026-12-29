/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.InjectiveHolomorphic
public import MathlibExt.Analysis.Complex.SeveralVariables.LocalDivision
public import MathlibExt.Analysis.FunctionalAnalysis.FiniteCodimensionalRange

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for holomorphic maps and ranges of finite codimension

An injective holomorphic function of one variable has nonzero derivative. Injectivity is needed: the
square has zero derivative at the origin. The range of the zero operator on a finite-dimensional
space has finite codimension.
-/

public section

open Complex

namespace MathlibExtTest.Analysis.Complex.InjectiveHolomorphic

/-- The derivative of an injective holomorphic function of one variable does not vanish. -/
theorem deriv_ne_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  have h := MathlibExt.Analysis.Complex.SeveralVariables.injective_fderiv_of_injOn rfl hU hf hinj hz
  intro h₀
  have h₁ : fderiv ℂ f z 1 = fderiv ℂ f z 0 := by rw [fderiv_apply_one_eq_deriv, h₀, map_zero]
  exact one_ne_zero (h h₁)

/-- The square is not injective near the origin, and its derivative vanishes there. -/
example : deriv (fun z : ℂ ↦ z ^ 2) 0 = 0 := by simp

example : ¬ ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ Set.InjOn (fun z : ℂ ↦ z ^ 2) U := by
  rintro ⟨U, hU, h₀, h⟩
  exact deriv_ne_zero hU (by fun_prop) h h₀ (by simp)

/-- The zero operator on a finite-dimensional space. -/
example {S B : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [CompleteSpace B] :
    FiniteDimensional ℂ (B ⧸ LinearMap.range ((0 : S →L[ℂ] B) : S →ₗ[ℂ] B)) :=
  MathlibExt.Analysis.FunctionalAnalysis.finiteDimensional_quotient_range_of_approx 0 ⊤ 0
    fun b ↦ ⟨b, 0, trivial, by simp, by simp⟩

end MathlibExtTest.Analysis.Complex.InjectiveHolomorphic
