/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ResolventTransform

/-!
# The Stieltjes transform of a probability measure

Mathlib's `MeasureTheory.resolventTransform` of a probability measure on `ℝ`, with values in `ℂ`,
on the open upper half-plane: there it is the integral of `((x : ℂ) - z)⁻¹`, whose integrand is
integrable, and it is holomorphic.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The Stieltjes transform of a probability measure `μ` on `ℝ` is
`m_μ(z) = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ` on the open upper half-plane
`{z : ℂ | 0 < z.im}`, where it is holomorphic. We reuse Mathlib's
`resolventTransform`; integrability records that the defining integral converges.

Sources: G. W. Anderson, A. Guionnet and O. Zeitouni,
*An Introduction to Random Matrices* (2010), Chapter 2, §2.4,
https://doi.org/10.1017/CBO9780511801334;
Z. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*,
2nd ed. (2010), Appendix B, https://link.springer.com/book/10.1007/978-1-4419-0661-8. -/
theorem stieltjesTransform_upperHalfPlane (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ (z : ℂ), 0 < z.im →
      Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹) μ ∧
        resolventTransform μ z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ) ∧
    DifferentiableOn ℂ (resolventTransform μ) {z : ℂ | 0 < z.im} := by
  have hz : ∀ z : ℂ, 0 < z.im → z ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro z hz ⟨x, -, rfl⟩
    simp at hz
  have hres : ∀ z : ℂ, (resolvent z : ℝ → ℂ) = fun x : ℝ => ((x : ℂ) - z)⁻¹ := by
    intro z
    funext x
    simp [resolvent, Ring.inverse_eq_inv']
  refine ⟨fun z hzim => ⟨?_, ?_⟩, fun z hzim => ?_⟩
  · rw [← hres z]
    exact integrable_resolvent (hz z hzim)
  · rw [resolventTransform_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun (hres z) x)
  · exact (hasDerivAt_resolventTransform z (hz z hzim)).differentiableAt.differentiableWithinAt

end ProbabilityTheory
