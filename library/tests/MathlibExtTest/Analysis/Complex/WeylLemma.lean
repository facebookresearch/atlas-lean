/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.Complex.WeylLemma

/-!
# Tests for Weyl's lemma for the Cauchy–Riemann operator
-/

open Set Filter Metric MeasureTheory
open scoped ContDiff ComplexConjugate Gradient

namespace MathlibExtTest.Analysis.Complex.WeylLemma

-- A continuous vector field on the plane without divergence and curl, in the sense of
-- distributions, is the complex conjugate of an entire function.
example {F : ℂ → ℂ} (hF : Continuous F)
    (h₁ : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ z, inner ℝ (F z) (∇ ψ z) = 0)
    (h₂ : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ z, inner ℝ (F z) (Complex.I * ∇ ψ z) = 0) :
    Differentiable ℂ fun z ↦ conj (F z) := by
  intro z
  -- the gradient of a test function vanishes outside its support
  have h₀ : ∀ ψ : ℂ → ℝ, tsupport ψ ⊆ ball z 2 → ∀ w ∉ ball z 2, ∇ ψ w = 0 := fun ψ hs w hw ↦ by
    rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hw (hs h), map_zero]
  obtain ⟨H, hH, hFH⟩ :=
    Complex.exists_differentiableOn_ae_eq_conj_of_integral_inner_gradient_eq_zero (F := F) (c := z)
      (R := 2) (R' := 1) (by norm_num) ((hF.continuousOn.integrableOn_compact
        (isCompact_closedBall z 2)).mono_set ball_subset_closedBall)
      (fun ψ hψ hc hs ↦ by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by simp [h₀ ψ hs w hw]]
        exact h₁ ψ hψ hc)
      (fun ψ hψ hc hs ↦ by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by simp [h₀ ψ hs w hw]]
        exact h₂ ψ hψ hc)
  have heq : EqOn (fun w ↦ conj (F w)) H (ball z 1) := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' measurableSet_ball).mpr (hFH.mono fun w hw hwz ↦ by simp [hw hwz]))
    isOpen_ball (Complex.continuous_conj.comp hF).continuousOn hH.continuousOn
  exact (hH.congr heq).differentiableAt (ball_mem_nhds z one_pos)

end MathlibExtTest.Analysis.Complex.WeylLemma
