/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace WantedExt.Analysis.TotalMassVelocityBoundaryFeedbackWanted

open scoped Interval

/-- **Scalar conservation law with total-mass velocity and boundary flux feedback.**
Fix a positive $C^1$ velocity $\lambda$ on $\mathbb R$, a reference density $\bar\rho$,
a feedback gain $k$, and an initial profile $\rho_0$ of class $C^1$ on $[0,1]$.
The classical trajectories are exactly the densities $\rho$ of class $C^1$ on
$[0,\infty)\times[0,1]$ satisfying the following conditions. With total mass
$W(t)=\int_0^1\rho(t,x)\,dx$, inflow flux $u(t)=\lambda(W(t))\rho(t,0)$, and
outflow flux $y(t)=\lambda(W(t))\rho(t,1)$, the conservation law
$\partial_t\rho(t,x)+\partial_x\bigl(\lambda(W(t))\rho(t,x)\bigr)=0$ holds for
$t>0$ and $0<x<1$. The initial condition is $\rho(0,x)=\rho_0(x)$ for $0\le x\le1$,
and the boundary condition is
$u(t)-\bar\rho\lambda(\bar\rho)=k\bigl(y(t)-\bar\rho\lambda(\bar\rho)\bigr)$ for $t>0$.

Source: J.-M. Coron and Z. Wang, “Output feedback stabilization for a scalar conservation
law with a nonlocal velocity,” SIAM Journal on Mathematical Analysis 45 (2013), 2646–2665,
§1, equations (1.1)–(1.6), doi:10.1137/120902203. -/
def_wanted classicalClosedLoopTrajectories
    (v : ℝ → ℝ) (_hv : ContDiff ℝ 1 v) (_hv_pos : ∀ w : ℝ, 0 < v w)
    (ρbar k : ℝ) (ρ₀ : ℝ → ℝ) (_hρ₀ : ContDiffOn ℝ 1 ρ₀ (Set.Icc 0 1)) :
    {S : Set (ℝ × ℝ → ℝ) //
      ∀ ρ : ℝ × ℝ → ℝ,
        let W : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..1, ρ (t, x)
        let u : ℝ → ℝ := fun t => v (W t) * ρ (t, 0)
        let y : ℝ → ℝ := fun t => v (W t) * ρ (t, 1)
        ρ ∈ S ↔
          ContDiffOn ℝ 1 ρ (Set.prod (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1)) ∧
          (∀ t : ℝ, 0 < t → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            deriv (fun s : ℝ => ρ (s, x)) t +
              deriv (fun z : ℝ => v (W t) * ρ (t, z)) x = 0) ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1, ρ (0, x) = ρ₀ x) ∧
          (∀ t : ℝ, 0 < t →
            u t - ρbar * v ρbar = k * (y t - ρbar * v ρbar)) }

end WantedExt.Analysis.TotalMassVelocityBoundaryFeedbackWanted
