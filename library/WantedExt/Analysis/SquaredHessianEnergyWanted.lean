/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Calculus.Hessian
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import MathlibExt.Geometry.Manifold.SmoothBoundary

@[expose] public section

namespace WantedExt.Analysis.SquaredHessianEnergyWanted

open MeasureTheory
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open scoped BigOperators ContDiff Manifold

/-- **Squared Hessian energy model.** A squared Hessian energy model on
$\Omega \subset \mathbb{R}^n$ consists of a functional $\Phi$ assigning a real number to each
real scalar field on $\mathbb{R}^n$ and a candidate stationarity predicate on such fields. The
domain $\Omega$ only indexes the model. The squared-Hessian formula for $\Phi$ and the
equivalence of the predicate with vanishing first variation are imposed by the separate defining
conditions for squared Hessian energy data. -/
structure SquaredHessianModel (n : ℕ) (Ω : Set (Rn n)) where
  energy : (Rn n → ℝ) → ℝ
  stationary : (Rn n → ℝ) → Prop

/-- **Squared Hessian energy data.** A model $M$ on $\Omega \subset \mathbb{R}^n$ is squared
Hessian energy data when, for every real field $u$ smooth up to the boundary of $\Omega$, its
energy is the squared Hessian functional
$\Phi[u] = \frac{1}{2}\int_{\Omega}\sum_{i,j=1}^{n}(\partial_i\partial_j u)^2\,dx$, the sum
running over all Hessian entries with each off-diagonal second derivative counted in both index
orders, and its stationarity predicate holds exactly where the first variation
$\delta\Phi[u;\eta] = \left.\frac{d}{ds}\right|_{s=0}\Phi[u+s\eta]$ vanishes for every variation
$\eta$ smooth up to the boundary. -/
def IsSquaredHessianModel (n : ℕ) (Ω : Set (Rn n)) (M : SquaredHessianModel n Ω) : Prop :=
  ∀ u : Rn n → ℝ, ContDiffOn ℝ ∞ u (closure Ω) →
    ((M.energy u = 1 / 2 * ∫ x in Ω,
      (∑ i : Fin n, ∑ j : Fin n, (MetaMathlibExt.hessianMatrix
        (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) (WithLp.ofLp x) i j) ^ 2) ∂volume)
    ∧ (M.stationary u ↔ (∀ η : Rn n → ℝ, ContDiffOn ℝ ∞ η (closure Ω) →
        deriv (fun s : ℝ => M.energy (u + s • η)) 0 = 0)))

/-- **Squared Hessian energy of a scalar field.** Let $\Omega \subset \mathbb{R}^n$ be a bounded
domain with smooth boundary. For a real field $u$ smooth up to the boundary of $\Omega$, the
squared Hessian energy is
$\Phi[u] = \frac{1}{2}\int_{\Omega}\sum_{i,j=1}^{n}(\partial_i\partial_j u)^2\,dx$, the Euclidean
sum of squares of all the Hessian entries: an off-diagonal second derivative occurs in both
index orders. A field $u$ smooth up to the boundary is stationary when its first variation
$\delta\Phi[u;\eta] = \left.\frac{d}{ds}\right|_{s=0}\Phi[u+s\eta]$ vanishes for each variation
$\eta$ smooth up to the boundary. When $n = 0$ the double sum is empty and the energy is $0$.

Source: Victor Ivrii, [Partial Differential Equations]
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=326),
University of Toronto APM346, snapshot of 7 June 2021, §10.4.5, Example 10.4.6, (10.4.33) and
its counting convention, p. 316; §§10.3.1–2, Definitions 10.3.1–2, p. 307. With no boundary
conditions stated, an admissible variation is formalized as a field smooth up to the boundary. -/
def_wanted squaredHessianEnergy (n : ℕ) (Ω : Set (Rn n))
    (hbdd : Bornology.IsBounded Ω)
    (hsmooth : Manifold.HasSmoothBoundary (𝓘(ℝ, Rn n)) Ω) :
    { M : SquaredHessianModel n Ω // IsSquaredHessianModel n Ω M }

end WantedExt.Analysis.SquaredHessianEnergyWanted
