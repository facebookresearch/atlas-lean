/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.GrowingDomain
public import Domains.Biology.Dynamics.TuringPatterns

/-!
# Base state, first-order system and Neumann modes under concentration-dependent growth

This module states, as a target, three facts about the one-dimensional reaction–diffusion model on
a domain whose growth rate depends on the concentrations, linearized about a spatially
homogeneous base state: the base state solves the model, perturbations of the concentrations and
of the stretch satisfy a first-order system whose concentration equation does not involve the
stretch perturbation, and the cosine coefficients of a classical solution of that equation each
obey a non-autonomous linear system.

## References

* [A. L. Krause, E. A. Gaffney and B. J. Walker, *Concentration-Dependent Domain Evolution in
  Reaction–Diffusion Systems*][krause2023domain] (not read; unverified)
-/

@[expose] public section

open Set Matrix
open Biology.GrowingDomain (IsSolution)
open MathlibExt.Biology.Dynamics.TuringPatterns (diffusionMatrix neumannWavenumber)

namespace WantedExt.Biology.GrowingDomainLinearizationWanted

/-- **Base state, first-order system and Neumann-mode reduction under concentration-dependent
growth.** Consider the one-dimensional reaction–diffusion model on a domain whose growth depends
on the concentrations (`IsSolution`), with $m = 2$ species, on the reference interval $[0, L]$,
$L > 0$, over $[0, T]$, $T > 0$: diffusivities $D = (D_1, D_2)$, reaction terms $f$ and growth
rate $S(t, u)$, so that the stretch $\mu$ of the domain obeys $\mu_t = S(t, u)\,\mu$ and the
concentrations obey $u_t = D\,\mu^{-1} \partial_X (\mu^{-1} \partial_X u) - S(t, u)\,u + f(u)$ in
the material coordinate $X$. The spatially homogeneous base state $(u^*(t), \mu^*(t))$ is defined
by $\frac{d\mu^*}{dt} = S(t, u^*)\,\mu^*$, $\frac{du^*}{dt} = -S(t, u^*)\,u^* + f(u^*)$,
$f(u^*(0)) = 0$ and $\mu^*(0) = 1$, where $f$ and $S(t, \cdot)$ are differentiable at $u^*(t)$ and
$t \mapsto S(t, u^*(t))$ is integrable on $[0, T]$. Write
$J_{ij} = \partial f_i / \partial u_j(u^*)$, $K_{ij} = u^*_i\,\partial S / \partial u_j(t, u^*)$ and
$M = J - K - S(t, u^*)\,I$, with $\nabla_u S$ the gradient of $S$ in $u$ at $(t, u^*)$, and let
$\psi_k(X) = \cos(k \pi X / L)$ be the Neumann eigenfunctions with $\rho_k = (k \pi / L)^2$. Then:

First, for $t \in [0, T]$, $\mu^*(t) = \exp\left(\int_0^t S(s, u^*(s))\,ds\right)$, and the base
state, with deformation $X \mapsto \mu^*(t)\,X$ and concentrations $u^*(t)$ at every point, solves
the model.
Second, take perturbations $u = u^* + \varepsilon U$ and $\mu = \mu^* + \varepsilon \nu$, a time
$t \in [0, T]$ and a point $X$ at which $U$ and $\nu$ are differentiable in $t$, $\nu$ is
differentiable in $X$, and $U$ is differentiable in $X$ near $X$ with $U_X$ differentiable at $X$.
The residuals of the two equations vanish at $\varepsilon = 0$, and their derivatives in
$\varepsilon$ at $\varepsilon = 0$ are $\nu_t - S\,\nu - \mu^*\,\nabla_u S \cdot U$ and
$U_t - (\mu^*)^{-2} D\,U_{XX} - M U$; so to first order
$\nu_t = S\,\nu + \mu^*\,\nabla_u S \cdot U$ and $U_t = (\mu^*)^{-2} D\,U_{XX} + M U$, and the
$U$-equation does not involve $\nu$.
Third, let $U$ be a classical solution of the $U$-equation on $(0, T) \times (0, L)$ with Neumann
ends: $U_t$ is continuous on $(0, T) \times [0, L]$, each $U(t, \cdot)$ is twice differentiable on
$[0, L]$ with $U_{XX}(t, \cdot)$ continuous, and $U_X(t, 0) = U_X(t, L) = 0$. Then for every $k$
the coefficient $V_k(t) = \int_0^L \psi_k(X)\,U(t, X)\,dX$ obeys
$\frac{dV_k}{dt} = \left(-\rho_k\,(\mu^*(t))^{-2} D + M(t)\right) V_k$ on $(0, T)$.

Writing the first-order system through the derivative in $\varepsilon$ of the residuals at
$\varepsilon = 0$ is introduced here, as is taking the mode coefficients as cosine projections
without the normalizing factors $1/L$ and $2/L$, which do not change the linear mode equations.
The page's condition $f(u^*(0)) = 0$ is kept without being needed.

Source: as stated on the repository page *Linear instability of homogeneous base states under
concentration-dependent growth*
(`linear-instability-on-concentration-dependent-growing-domains.md` in
`reaction-diffusion-on-concentration-dependent-growing-domains` under
`graph/roadmap/Biology/pattern-formation`), which credits [A. L. Krause, E. A. Gaffney and
B. J. Walker, *Concentration-Dependent Domain Evolution in Reaction–Diffusion Systems*
(Section 3, Eqs. (16)–(22))][krause2023domain] (not read; unverified). -/
public theorem_wanted homogeneous_base_state_linearization {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    (D : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (S : ℝ → (Fin 2 → ℝ) → ℝ)
    (uStar : ℝ → Fin 2 → ℝ) (μStar : ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (uStar t))
    (hS : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (S t) (uStar t))
    (hSint : IntervalIntegrable (fun s => S s (uStar s)) MeasureTheory.volume 0 T)
    (huStar : ∀ t ∈ Icc 0 T, HasDerivAt uStar (-S t (uStar t) • uStar t + f (uStar t)) t)
    (hμStar : ∀ t ∈ Icc 0 T, HasDerivAt μStar (S t (uStar t) * μStar t) t)
    (_hf₀ : f (uStar 0) = 0) (hμ₀ : μStar 0 = 1) :
    let gradS : ℝ → Fin 2 → ℝ := fun t j => fderiv ℝ (S t) (uStar t) (Pi.single j 1)
    let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t i j => fderiv ℝ f (uStar t) (Pi.single j 1) i
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t i j => uStar t i * gradS t j
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => J t - K t - S t (uStar t) • 1
    let Dm : Matrix (Fin 2) (Fin 2) ℝ := diffusionMatrix (D 0) (D 1)
    ((∀ t ∈ Icc 0 T, μStar t = Real.exp (∫ s in (0 : ℝ)..t, S s (uStar s))) ∧
      IsSolution ((fun y : ℝ => fun _ : Fin 1 => y) '' Icc 0 L) T D f S
        (fun t X => μStar t • X) (fun t _ => uStar t)) ∧
    (∀ (U : ℝ → ℝ → Fin 2 → ℝ) (ν : ℝ → ℝ → ℝ), ∀ t ∈ Icc 0 T, ∀ X : ℝ,
      DifferentiableAt ℝ (fun s => U s X) t → DifferentiableAt ℝ (fun s => ν s X) t →
      DifferentiableAt ℝ (ν t) X → (∀ᶠ Y in nhds X, DifferentiableAt ℝ (U t) Y) →
      DifferentiableAt ℝ (deriv (U t)) X →
      let resμ : ℝ → ℝ → ℝ → ℝ := fun ε t X =>
        deriv (fun s => μStar s + ε * ν s X) t -
          S t (uStar t + ε • U t X) * (μStar t + ε * ν t X)
      let resu : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun ε t X k =>
        deriv (fun s => uStar s k + ε * U s X k) t -
          D k * ((μStar t + ε * ν t X)⁻¹ *
            deriv (fun Y => (μStar t + ε * ν t Y)⁻¹ *
              deriv (fun Z => uStar t k + ε * U t Z k) Y) X) +
          (uStar t k + ε * U t X k) * S t (uStar t + ε • U t X) - f (uStar t + ε • U t X) k
      resμ 0 t X = 0 ∧ resu 0 t X = 0 ∧
        HasDerivAt (fun ε => resμ ε t X)
          (deriv (fun s => ν s X) t - S t (uStar t) * ν t X -
            μStar t * (gradS t ⬝ᵥ U t X)) 0 ∧
        HasDerivAt (fun ε => resu ε t X)
          (deriv (fun s => U s X) t - (μStar t ^ 2)⁻¹ • (Dm *ᵥ deriv (deriv (U t)) X) -
            M t *ᵥ U t X) 0) ∧
    (∀ (U Ut Ux Uxx : ℝ → ℝ → Fin 2 → ℝ),
      ContinuousOn (fun p : ℝ × ℝ => Ut p.1 p.2) (Ioo 0 T ×ˢ Icc 0 L) →
      (∀ t ∈ Ioo 0 T, ∀ X ∈ Icc 0 L, HasDerivAt (fun s => U s X) (Ut t X) t ∧
        HasDerivWithinAt (U t) (Ux t X) (Icc 0 L) X ∧
        HasDerivWithinAt (Ux t) (Uxx t X) (Icc 0 L) X) →
      (∀ t ∈ Ioo 0 T, ContinuousOn (Uxx t) (Icc 0 L) ∧ Ux t 0 = 0 ∧ Ux t L = 0) →
      (∀ t ∈ Ioo 0 T, ∀ X ∈ Ioo 0 L,
        Ut t X = (μStar t ^ 2)⁻¹ • (Dm *ᵥ Uxx t X) + M t *ᵥ U t X) →
      ∀ (k : ℕ), ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s => ∫ X in (0 : ℝ)..L, Real.cos (neumannWavenumber L k * X) • U s X)
          ((-(neumannWavenumber L k ^ 2 * (μStar t ^ 2)⁻¹) • Dm + M t) *ᵥ
            ∫ X in (0 : ℝ)..L, Real.cos (neumannWavenumber L k * X) • U t X) t)

end WantedExt.Biology.GrowingDomainLinearizationWanted
