/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.PDE.ScalarConservationLaw
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Analysis.ViscousBurgersScalingWeightsWanted

open MetaMathlibExt (partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)

/-- **Scaling weights for the viscous Burgers equation.** Let $u:\mathbb{R}^2\to\mathbb{R}$ be
$C^2$ on $\mathbb{R}\times(0,\infty)$ and solve $u_t+u u_x=u_{xx}$ there. Let
$\alpha,\beta\in\mathbb{R}$. The coordinate representation is $(t,x)$; the notation
$u(x,t)$ places the spatial argument first.
For $\lambda>0$, put $u_\lambda(x,t)=\lambda^\beta
u(\lambda x,\lambda^\alpha t)$ and $q=(\lambda x,\lambda^\alpha t)$.
At every $x\in\mathbb{R}$ and $t>0$,
$(u_\lambda)_t(x,t)=\lambda^{(\alpha+\beta)}u_t(q)$,
$u_\lambda(x,t)(u_\lambda)_x(x,t)=
\lambda^{(2\beta+1)}u(q)u_x(q)$, and
$(u_\lambda)_{xx}(x,t)=\lambda^{(\beta+2)}u_{xx}(q)$.
Thus the three weights $\alpha+\beta$, $2\beta+1$, and $\beta+2$ are equal
if and only if $\alpha=2$ and $\beta=1$.
For these exponents, if $u_\lambda(x,t)=u(x,t)$ for every $\lambda>0$,
$x\in\mathbb{R}$, and $t>0$, then
$u(x,t)=t^{(-1/2)}\phi(x t^{(-1/2)})$, with $\phi(\xi)=u(\xi,1)$.
The $C^2$ hypothesis specifies the classical interpretation of the differential terms.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4,
(3.B.7), and the profile (3.B.3), pp. 116–117,
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127. -/
theorem_wanted viscous_burgers_scaling_weights
    (α β : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (hu : ContDiffOn ℝ 2 u {p | 0 < p 0})
    (hburgers : ∀ p : Fin 2 → ℝ, 0 < p 0 →
      partialDeriv u 0 p + u p * partialDeriv u 1 p =
        partialDeriv (partialDeriv u 1) 1 p) :
    let point : ℝ → ℝ → (Fin 2 → ℝ) := fun x t =>
      (EuclideanSpace.equiv (Fin 2) ℝ)
        (spacetimePoint ((EuclideanSpace.equiv (Fin 1) ℝ).symm ![x]) t);
    let dilation : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun lam p =>
      point (lam * p 1) (Real.rpow lam α * p 0);
    let scaled : ℝ → (Fin 2 → ℝ) → ℝ := fun lam p =>
      Real.rpow lam β * u (dilation lam p);
    (∀ (lam : ℝ), 0 < lam → ∀ p : Fin 2 → ℝ, 0 < p 0 →
      partialDeriv (scaled lam) 0 p =
          Real.rpow lam (α + β) * partialDeriv u 0 (dilation lam p) ∧
      scaled lam p * partialDeriv (scaled lam) 1 p =
          Real.rpow lam (2 * β + 1) *
            (u (dilation lam p) * partialDeriv u 1 (dilation lam p)) ∧
      partialDeriv (partialDeriv (scaled lam) 1) 1 p =
          Real.rpow lam (β + 2) *
            partialDeriv (partialDeriv u 1) 1 (dilation lam p)) ∧
    ((α + β = 2 * β + 1 ∧ 2 * β + 1 = β + 2) ↔ α = 2 ∧ β = 1) ∧
    (α = 2 → β = 1 →
      (∀ (lam : ℝ), 0 < lam → ∀ p : Fin 2 → ℝ, 0 < p 0 → scaled lam p = u p) →
      ∀ (x t : ℝ), 0 < t →
        u (point x t) =
          Real.rpow t (-(1 / 2 : ℝ)) *
            u (point (x * Real.rpow t (-(1 / 2 : ℝ))) 1))

end WantedExt.Analysis.ViscousBurgersScalingWeightsWanted
