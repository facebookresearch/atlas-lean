/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Hessian
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

/-! # Local energy flux for the biharmonic wave equation -/

open scoped BigOperators ContDiff

open MetaMathlibExt
open MathlibExt.Probability.FokkerPlanck

namespace WantedExt.Physics.BiharmonicWaveLocalEnergyFluxWanted

/-- **Local energy flux for the biharmonic wave equation.** Let $u(x,t)$ be a real solution of class
$C^4$ of $u_{tt} + \Delta_x^2 u = 0$ on an open region of $\mathbb{R}^n \times \mathbb{R}$ with
$n \ge 1$, where $\Delta_x^2 = \Delta_x\Delta_x$ is the squared spatial Laplacian. Write
$u_{ij} = \partial_{x_j}\partial_{x_i}u$ for the entries of the spatial Hessian and
$u_t = \partial_t u$. Define the energy density $e = \tfrac12(u_t^2 + \sum_{i,j}u_{ij}^2)$ and the
flux components $J_k = u_t\,\partial_{x_k}\Delta_x u - \sum_j u_{jk}\,\partial_{x_j}u_t$. Then
$\partial_t e + \sum_k \partial_{x_k}J_k = 0$ pointwise on that region.

Sources: V. Ivrii, Partial Differential Equations, University of Toronto, §14.1.2, Example 14.1.3,
(14.1.16)–(14.1.17); scalar conservation law (14.1.7). -/
public theorem_wanted biharmonic_wave_local_energy_flux (n : ℕ) (u : (Fin n → ℝ) → ℝ → ℝ)
    (Ω : Set ((Fin n → ℝ) × ℝ)) (hΩ : IsOpen Ω)
    (hn : 1 ≤ n)
    (hu : ContDiffOn ℝ 4 (fun q : (Fin n → ℝ) × ℝ => u q.1 q.2) Ω)
    (hPDE : ∀ x t, (x, t) ∈ Ω → deriv (deriv (u x)) t +
      divergence (grad (fun y => divergence (grad (fun z => u z t)) y)) x = 0)
    (x : Fin n → ℝ) (t : ℝ) (hmem : (x, t) ∈ Ω) :
    deriv (fun s => (1 / 2 : ℝ) * ((deriv (u x) s) ^ 2 +
      ∑ i, ∑ j, (hessianMatrix (fun y => u y s) x i j) ^ 2)) t +
      divergence (fun y k => deriv (u y) t *
        pderiv k (fun z => divergence (grad (fun w => u w t)) z) y -
        (∑ j, hessianMatrix (fun z => u z t) y k j *
          pderiv j (fun z => deriv (u z) t) y)) x = 0

end WantedExt.Physics.BiharmonicWaveLocalEnergyFluxWanted
