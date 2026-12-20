/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.Duhamel
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integrated form of compartmental epidemic models -/

@[expose] public section

namespace WantedExt.Biology.IntegratedCompartmentalModelsWanted

open MeasureTheory Filter
open scoped Topology

/-- For real $N$ (the population size) and $x$, the response is $\Psi(x) = N(1 - e^{-x})$: the
cumulative incidence as a function of the cumulative force of infection $x$. -/
noncomputable def response (N x : ℝ) : ℝ := N * (1 - Real.exp (-x))

/-- The infectivity kernel $A(\tau) = U e^{\tau\Sigma} V$ of the finite-dimensional realization
given by a linear functional $U$ on $\mathbb R^n$ (a row vector), a linear map $\Sigma$ of
$\mathbb R^n$ and a vector $V \in \mathbb R^n$ (a column vector), at a real time $\tau$. -/
noncomputable def infectionKernel {n : ℕ}
    (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ) (τ : ℝ) : ℝ :=
  U ((NormedSpace.exp (τ • sigma)) V)

/-- The integrated compartment state of a cumulative infection history $w$ is
$Q(t) = \int_0^\infty \Psi(w(t-\tau))\, e^{\tau\Sigma} V\, d\tau$, where $\Psi(x) = N(1 - e^{-x})$
for a real $N$, $\Sigma$ is a linear map of $\mathbb R^n$ and $V \in \mathbb R^n$ (the integral is
taken to be $0$ when the integrand is not integrable). -/
noncomputable def integratedState {n : ℕ} (N : ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (w : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V

/-- The standard compartment state of an incidence history $FS$, with force of infection $F$ and
susceptibles $S$, is $Y(t) = \int_0^\infty F(t-\tau) S(t-\tau)\, e^{\tau\Sigma} V\, d\tau$, where
$\Sigma$ is a linear map of $\mathbb R^n$ and $V \in \mathbb R^n$ (the integral is taken to be $0$
when the integrand is not integrable). -/
noncomputable def standardState {n : ℕ}
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (F S : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Ici (0 : ℝ), (F (t - τ) * S (t - τ)) •
    (NormedSpace.exp (τ • sigma)) V

/-- The cumulative force of infection $w$ solves the renewal equation when
$w(t) = \int_0^\infty A(\tau)\, \Psi(w(t-\tau))\, d\tau$ for every real $t$, with kernel
$A(\tau) = U e^{\tau\Sigma} V$, for a linear functional $U$ on $\mathbb R^n$, a linear map $\Sigma$
of $\mathbb R^n$ and a vector $V \in \mathbb R^n$, and $\Psi(x) = N(1 - e^{-x})$ for a real $N$. -/
def RenewalEquation {n : ℕ} (N : ℝ) (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (w : ℝ → ℝ) : Prop :=
  ∀ t, w t = ∫ τ in Set.Ici (0 : ℝ),
    infectionKernel U sigma V τ * response N (w (t - τ))

/-- The closed integrated compartmental ODE on all real times: $Q : \mathbb R \to \mathbb R^n$ is
differentiable at every real $t$ with $\dot Q(t) = \Sigma Q(t) + \Psi(UQ(t))\, V$, where $U$ is a
linear functional on $\mathbb R^n$, $\Sigma$ a linear map of $\mathbb R^n$, $V \in \mathbb R^n$ and
$\Psi(x) = N(1 - e^{-x})$ for a real $N$. -/
def IntegratedODE {n : ℕ} (N : ℝ) (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (Q : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t, HasDerivAt Q (sigma (Q t) + response N (U (Q t)) • V) t

/-- Vanishing homogeneous contribution from the infinite past, for $Q : \mathbb R \to \mathbb R^n$
and a linear map $\Sigma$ of $\mathbb R^n$: for every real $t$, $e^{(t-s)\Sigma} Q(s) \to 0$ as
$s \to -\infty$. -/
def PastBoundary {n : ℕ}
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Q : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t, Tendsto (fun s => (NormedSpace.exp ((t - s) • sigma)) (Q s)) atBot (𝓝 0)

/-- **Integrated form of compartmental epidemic models.** Let `N > 0`. The state space is
`ℝⁿ`, `U` represents a row vector, `V` a column vector, and `sigma` the compartment matrix.
Its complex spectrum lies in the open left half-plane, and the realized infectivity kernel
is nonnegative. Write `Ψ(x) = N (1 - exp(-x))`.

A continuous cumulative history tending to zero in the infinite past and satisfying
renewal has the convolution state `Q`; this state satisfies
`Q' = sigma Q + Ψ(UQ) V` and `w = UQ`. Conversely, an all-real-time solution of this ODE
has the convolution representation and satisfies renewal provided its homogeneous
contribution vanishes in the infinite past. Boundedness on `(-∞, 0]` suffices for this
boundary condition. In the converse, improper integrals are stated as limits of
finite-interval integrals; when the vector integrand is absolutely integrable, the
Bochner convolution and renewal equalities also hold.

For the Kermack–McKendrick system `S' = -FS` and `F = A * (FS)`, the cumulative force
`w(t) = ∫_{-∞}^t F` gives `S(t) = N exp(-w(t))`, renewal, and the integrated ODE.
The convolution state `Y` satisfies `Y' = sigma Y + (FS) V`, `F = UY`, and
`Q(t) = ∫_{-∞}^t Y`. Continuity of `F`, its nonnegativity, finite cumulative force on
every past half-line, `F(-∞) = 0`, and `S(-∞) = N` make the page's history and
improper-integral assumptions explicit. No entrywise positivity of `U`, `V`, or
`sigma` is required.

Prerequisite: `MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants`.
Source: O. Diekmann and H. Inaba, "A systematic procedure for incorporating separable
static heterogeneity into compartmental epidemic models", Journal of Mathematical
Biology (2023), Sections 2–4, Equations (2.1)–(2.6), (3.1)–(3.5), and (4.1)–(4.11),
https://doi.org/10.1007/s00285-023-01865-0. The past boundary condition corrects the
unqualified converse printed after Equation (3.5). The source does not state the boundedness
criterion for the boundary condition, nor the stability, continuity and integrability
assumptions. -/
public theorem_wanted integrated_compartmental_models
    (n : ℕ) (N : ℝ) (hN : 0 < N)
    (U : (Fin n → ℝ) →L[ℝ] ℝ)
    (sigma : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (V : Fin n → ℝ)
    (hstable : ∀ z ∈ spectrum ℂ
      ((LinearMap.toMatrix' sigma.toLinearMap).map Complex.ofReal), z.re < 0)
    (hkernel : ∀ τ, 0 ≤ τ → 0 ≤ infectionKernel U sigma V τ) :
    (∀ (w : ℝ → ℝ) (hw : Continuous w) (hwpast : Tendsto w atBot (𝓝 0))
      (hrenewal : RenewalEquation N U sigma V w),
      (∀ t, IntegrableOn
        (fun τ => response N (w (t - τ)) • (NormedSpace.exp (τ • sigma)) V)
        (Set.Ici (0 : ℝ))) ∧
      IntegratedODE N U sigma V (integratedState N sigma V w) ∧
      (∀ t, w t = U (integratedState N sigma V w t))) ∧
    (∀ (Q : ℝ → (Fin n → ℝ)) (hode : IntegratedODE N U sigma V Q)
      (hboundary : PastBoundary sigma Q),
      (∀ t, Tendsto
        (fun r => ∫ τ in (0 : ℝ)..r,
          response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V)
        atTop (𝓝 (Q t))) ∧
      (∀ t, Tendsto
        (fun r => ∫ τ in (0 : ℝ)..r,
          infectionKernel U sigma V τ * response N (U (Q (t - τ))))
        atTop (𝓝 (U (Q t)))) ∧
      (∀ (hint : ∀ t, IntegrableOn
        (fun τ => response N (U (Q (t - τ))) • (NormedSpace.exp (τ • sigma)) V)
        (Set.Ici (0 : ℝ))),
        Q = integratedState N sigma V (fun t => U (Q t)) ∧
        RenewalEquation N U sigma V (fun t => U (Q t)))) ∧
    (∀ (Q : ℝ → (Fin n → ℝ))
      (hbounded : ∃ C : ℝ, ∀ s, s ≤ 0 → ‖Q s‖ ≤ C), PastBoundary sigma Q) ∧
    (∀ (F S : ℝ → ℝ) (hF : Continuous F) (hFnonneg : ∀ t, 0 ≤ F t)
      (hFint : ∀ t, IntegrableOn F (Set.Iic t))
      (hFpast : Tendsto F atBot (𝓝 0))
      (hS : ∀ t, HasDerivAt S (-(F t * S t)) t)
      (hSpast : Tendsto S atBot (𝓝 N))
      (hforce : ∀ t, F t = ∫ τ in Set.Ici (0 : ℝ),
        infectionKernel U sigma V τ * F (t - τ) * S (t - τ)),
      let w : ℝ → ℝ := fun t => ∫ s in Set.Iic t, F s
      let Q := integratedState N sigma V w
      let Y := standardState sigma V F S
      (∀ t, HasDerivAt w (F t) t) ∧
      (∀ t, S t = N * Real.exp (-w t)) ∧
      RenewalEquation N U sigma V w ∧
      IntegratedODE N U sigma V Q ∧
      (∀ t, w t = U (Q t)) ∧
      (∀ t, HasDerivAt Y (sigma (Y t) + (F t * S t) • V) t) ∧
      (∀ t, F t = U (Y t)) ∧
      (∀ t, IntegrableOn Y (Set.Iic t)) ∧
      (∀ t, Q t = ∫ s in Set.Iic t, Y s))

end WantedExt.Biology.IntegratedCompartmentalModelsWanted
