/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.Fejer
import MathlibExt.Analysis.Fourier.AddCircle.Localization

/-!
# Pointwise Fourier convergence from differentiability at one point

Differentiability bounds the increment from the given point by a constant times the distance
from it. The lifted function thus satisfies the local Lipschitz criterion on the circle.
-/

open Filter Real Topology
open MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable
open MathlibExt.Analysis.FourierConvergenceWanted.Analysis

namespace Function.Periodic

/-- Let $f : \mathbb{R} \to \mathbb{C}$ be continuous and $2\pi$-periodic. Suppose $f$ is
differentiable over $\mathbb{R}$ at $x_0 \in [-\pi,\pi]$. The interval only selects a
representative: the derivative is two-sided even at the endpoints.
Then the symmetric sums $\sum_{k=-N}^N \widehat f(k)e^{ikx_0}$ tend to $f(x_0)$ as
$N \to \infty$ through the natural numbers. For each integer $k$, `fourierPartialSum` uses
$\widehat f(k) = \frac{1}{2\pi}\int_0^{2\pi} f(t)e^{-ikt}\,dt$, equivalently the same integral
with limits $-\pi$ and $\pi$ since the integrand is $2\pi$-periodic.

Source: [J. Kinnunen, *Partial Differential Equations* (§2.10, Theorem 2.49, pp. 34–35;
§2.3, Definition 2.18 and Remark 2.19(1), pp. 15–16)][kinnunen2025pde] (not read; unverified).
This attribution follows the ATLAS roadmap. The proof here uses the local Lipschitz criterion
on the circle. -/
public theorem tendsto_fourierPartialSum_of_differentiableAt {f : ℝ → ℂ}
    (hper : Function.Periodic f (2 * π)) (hcont : Continuous f) {x₀ : ℝ}
    (_hx : x₀ ∈ Set.Icc (-π) π) (hdiff : DifferentiableAt ℝ f x₀) :
    Tendsto (fun N : ℕ ↦ fourierPartialSum f N x₀) atTop (𝓝 (f x₀)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨M, hM, δ, hδ, hbound⟩ := hdiff.isBigO_sub.exists_mem_basis Metric.nhds_basis_ball
  have hint := (liftPeriodicContinuousMap hper hcont).continuous.integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (.of_compactSpace _)
  simp_rw [fourierPartialSum_eq_partialFourierSum hper hcont]
  rw [← liftPeriodicContinuousMap_coe_two_pi hper hcont x₀]
  refine AddCircle.tendsto_partialFourierSum_of_local_lipschitz hint _ hδ hM.le ?_
  intro t ht
  simp only [← AddCircle.coe_add, liftPeriodicContinuousMap_coe_two_pi]
  have hmem : x₀ + t ∈ Metric.ball x₀ δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using ht
  simpa only [add_sub_cancel_left, Real.norm_eq_abs] using hbound (x₀ + t) hmem

end Function.Periodic
