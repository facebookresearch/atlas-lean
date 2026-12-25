/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Analysis.Complex.HolomorphicGradient

/-!
# Tests for gradients of real functions on the plane and holomorphic maps
-/

open Set MeasureTheory
open scoped ComplexConjugate Gradient

namespace MathlibExtTest.Analysis.Complex.HolomorphicGradient

-- Composition with the multiplication by `a` multiplies the gradient by the conjugate of `a`.
example {f : ℂ → ℝ} (hf : Differentiable ℝ f) (a z : ℂ) :
    ∇ (fun w ↦ f (a * w)) z = conj a * ∇ f (a * z) :=
  Complex.gradient_comp_of_hasDerivAt (hf _) (by simpa using (hasDerivAt_id z).const_mul a)

-- The real and the imaginary part of a holomorphic function have orthogonal gradients of the same
-- length.
example {s : ℂ → ℂ} {s' z : ℂ} (hs : HasDerivAt s s' z) :
    inner ℝ (∇ (fun w ↦ (s w).re) z) (∇ (fun w ↦ (s w).im) z) = 0 ∧
      ‖∇ (fun w ↦ (s w).re) z‖ = ‖∇ (fun w ↦ (s w).im) z‖ := by
  rw [(Complex.hasGradientAt_re hs).gradient, (Complex.hasGradientAt_im hs).gradient]
  exact ⟨by simp [Complex.inner, mul_comm], by simp⟩

-- The Dirichlet integral is invariant under injective holomorphic maps.
example {s : Set ℂ} (hs : MeasurableSet s) {τ τ' : ℂ → ℂ} (hτ : ∀ z ∈ s, HasDerivAt τ (τ' z) z)
    (hinj : InjOn τ s) {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∫ w in τ '' s, inner ℝ (∇ f w) (∇ g w) = ∫ z in s, inner ℝ (∇ (f ∘ τ) z) (∇ (g ∘ τ) z) := by
  rw [Complex.setIntegral_image_inner hs hτ hinj]
  exact setIntegral_congr_fun hs fun z hz ↦ by
    simp only [Complex.gradient_comp_of_hasDerivAt (hf _) (hτ z hz),
      Complex.gradient_comp_of_hasDerivAt (hg _) (hτ z hz)]

end MathlibExtTest.Analysis.Complex.HolomorphicGradient
