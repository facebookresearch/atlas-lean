/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Testing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Returning to the scalar weak equation

Combine only integrable pairings. The two terms involving the real shift cancel before
any claim about the original equation is made.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

variable {n : ℕ} {μ σ : Measure (ℝ × E n)}

/-- Given `L²` classes for value, diffusion fluxes, reaction and boundary load and the
weighted scalar tests, suppose the original fields and tests agree almost everywhere
with the specified rescalings. The shifted inner-product balance gives exactly the scalar
weak identity with the derivative on the unweighted time test. -/
public theorem unscale (l : ℝ) (θ : ℝ → ℝ) (ζ : E n → ℝ) (dζ : Fin n → E n → ℝ)
    (γ : E n → ℝ) (a Y : ℝ → E n → ℝ) (dY : Fin n → ℝ → E n → ℝ) (R b : ℝ → E n → ℝ)
    (u f z v : Lp ℝ 2 μ) (g w : Lp ℝ 2 σ) (d q : Fin n → Lp ℝ 2 μ)
    (hu : ∀ᵐ p ∂μ, Y p.1 p.2 = Real.exp (l * p.1) * u p)
    (hd : ∀ k, ∀ᵐ p ∂μ, a p.1 p.2 * dY k p.1 p.2 = Real.exp (l * p.1) * d k p)
    (hf : ∀ᵐ p ∂μ, R p.1 p.2 = Real.exp (l * p.1) * f p)
    (hg : ∀ᵐ p ∂σ, b p.1 p.2 = Real.exp (l * p.1) * g p)
    (hz : ∀ᵐ p ∂μ, z p = -(Real.exp (l * p.1) * (deriv θ p.1 + l * θ p.1)) * ζ p.2)
    (hv : ∀ᵐ p ∂μ, v p = Real.exp (l * p.1) * θ p.1 * ζ p.2)
    (hw : ∀ᵐ p ∂σ, w p = Real.exp (l * p.1) * θ p.1 * γ p.2)
    (hq : ∀ k, ∀ᵐ p ∂μ, q k p = Real.exp (l * p.1) * θ p.1 * dζ k p.2)
    (he : ⟪u, z⟫ + ((∑ k, ⟪d k, q k⟫) - ⟪f, v⟫ + l * ⟪u, v⟫) = ⟪g, w⟫) :
    ∫ p, (-(deriv θ p.1 * Y p.1 p.2 * ζ p.2) + θ p.1 *
      (a p.1 p.2 * ∑ k, dY k p.1 p.2 * dζ k p.2 - R p.1 p.2 * ζ p.2)) ∂μ =
      ∫ p, θ p.1 * b p.1 p.2 * γ p.2 ∂σ := by
  have hvol : (∫ p, (-(deriv θ p.1 * Y p.1 p.2 * ζ p.2) + θ p.1 *
      (a p.1 p.2 * ∑ k, dY k p.1 p.2 * dζ k p.2 - R p.1 p.2 * ζ p.2)) ∂μ) =
      ⟪u, z⟫ + ((∑ k, ⟪d k, q k⟫) - ⟪f, v⟫ + l * ⟪u, v⟫) := by
    have hdq (k) := L2.integrable_inner (𝕜 := ℝ) (d k) (q k)
    have hsum := integrable_finsetSum Finset.univ (fun k _ => hdq k)
    have huv := (L2.integrable_inner (𝕜 := ℝ) u v).const_mul l
    have hfv := L2.integrable_inner (𝕜 := ℝ) f v
    have huz := L2.integrable_inner (𝕜 := ℝ) u z
    have h₀ : Integrable (fun p => (∑ k, ⟪d k p, q k p⟫) - ⟪f p, v p⟫) μ := hsum.sub hfv
    have h₀' : Integrable (fun p => (∑ k, ⟪d k p, q k p⟫) - ⟪f p, v p⟫ + l * ⟪u p, v p⟫) μ :=
      h₀.add huv
    simp only [L2.inner_def]
    rw [← integral_finsetSum _ (fun k _ => hdq k), ← integral_sub hsum hfv,
      ← integral_const_mul, ← integral_add h₀ huv, ← integral_add huz h₀']
    apply integral_congr_ae
    filter_upwards [hu, hf, hz, hv, ae_all_iff.mpr hd, ae_all_iff.mpr hq]
      with p h₁ h₂ h₃ h₄ h₅ h₆
    have hgrad : a p.1 p.2 * ∑ k, dY k p.1 p.2 * dζ k p.2 =
        Real.exp (l * p.1) * ∑ k, d k p * dζ k p.2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, h₅ k, mul_assoc]
    have hpair : (∑ k, ⟪d k p, q k p⟫) =
        Real.exp (l * p.1) * θ p.1 * ∑ k, d k p * dζ k p.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Real.inner_apply, h₆]; ring
    rw [h₁, h₂, hgrad, hpair, h₃, h₄]
    simp only [Real.inner_apply]
    ring
  rw [hvol, he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg, hw] with p h₁ h₂
  rw [Real.inner_apply, h₁, h₂]
  ring

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
