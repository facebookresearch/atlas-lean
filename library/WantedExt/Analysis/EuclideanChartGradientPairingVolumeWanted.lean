/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gradient pairing and volume in Euclidean chart coordinates (wanted)

Coordinate expressions for the Euclidean gradient pairing and volume element under a smooth
diffeomorphism between open sets of Euclidean space.
-/

@[expose] public section

namespace WantedExt.Analysis.EuclideanChartGradientPairingVolumeWanted

open MeasureTheory
open MetaMathlibExt
open MathlibExt.Probability.FokkerPlanck
open scoped Matrix ContDiff BigOperators

/-- **Gradient pairing and volume in Euclidean chart coordinates.** Let $s, t \subseteq
\mathbb{R}^n$,
$n \ge 1$, be open, and let $\Phi$ be smooth and injective on $s$ with $\Phi(s) = t$ and
$\det D\Phi(q) \ne 0$ for every $q \in s$ (so $\Phi$ is a diffeomorphism of $s$ onto $t$); write
$x = \Phi(q)$. Write $J = D\Phi$ for its Jacobian, $g_{jk} = \partial_j \Phi \cdot \partial_k \Phi$
for the metric coefficients, $(g^{jk}) = (g_{jk})^{-1}$ for the inverse metric and
$w = \sqrt{\det(g_{jk})}$ for the volume weight. For real functions $u, v$ differentiable on $t$
write $U = u \circ \Phi$ and $V = v \circ \Phi$. Then the Euclidean gradient pairing and volume
element have the coordinate expressions
$$(\nabla u \cdot \nabla v) \circ \Phi = \sum_{j,k=1}^n g^{jk} \, \partial_j U \, \partial_k V,
\qquad dx = w \, dq.$$
The pairing identity holds at every $q \in s$, and $dx = w \, dq$ means
$\int_t f \, dx = \int_s f(\Phi(q)) \, w(q) \, dq$ for every real function $f$, both integrals
being $0$ when the integrand is not integrable.

Sources: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, length element and dual metric
(6.3.5)″–(6.3.6)″ and the volume element just before (6.3.9), p. 223; transformation of gradient
components in §6.3.1, p. 220
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=233). -/
theorem_wanted euclidean_chart_gradient_pairing_volume
    {n : ℕ} (hn : 0 < n)
    (s t : Set (Fin n → ℝ)) (hs : IsOpen s) (ht : IsOpen t)
    (Φ : (Fin n → ℝ) → (Fin n → ℝ))
    (hΦ : ContDiffOn ℝ ∞ Φ s)
    (h_inj : Set.InjOn Φ s) (h_image : Φ '' s = t)
    (h_det : ∀ q ∈ s, Matrix.det (jacobianMatrix Φ q) ≠ 0)
    (u v : (Fin n → ℝ) → ℝ)
    (hu : DifferentiableOn ℝ u t) (hv : DifferentiableOn ℝ v t) :
    (∀ q ∈ s,
      ∑ i : Fin n, grad u (Φ q) i * grad v (Φ q) i =
        ∑ j : Fin n, ∑ k : Fin n,
          (((jacobianMatrix Φ q)ᵀ * jacobianMatrix Φ q)⁻¹ j k) *
            pderiv j (u ∘ Φ) q * pderiv k (v ∘ Φ) q)
    ∧
    (∀ g : (Fin n → ℝ) → ℝ,
      ∫ x in t, g x ∂volume =
        ∫ q in s,
          Real.sqrt
            (Matrix.det
              ((jacobianMatrix Φ q)ᵀ * jacobianMatrix Φ q)) •
          g (Φ q) ∂volume)

end WantedExt.Analysis.EuclideanChartGradientPairingVolumeWanted
