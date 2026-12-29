/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.RicciardiTransfer
public import WantedExt.Biology.Neuroscience.SiegertFormulaWanted
public import Domains.Biology.Biophysics.IntegrateAndFire.PopulationFokkerPlanck

/-!
# Ricciardi transfer function and self-consistent population rates

`ricciardi_transferFunction` states the properties of the Ricciardi transfer function
`Domains.Biology.Neuroscience.RicciardiTransfer.transferFunction` `φ` of a leaky
integrate-and-fire neuron with time constant `τ` and input of mean `μ` and noise intensity
`σ > 0`: a rate `q` makes the stationary profile with rate `q` and the refractory mass `q t_ref`
add up to one exactly when `q = φ(μ, σ)`; for an Ornstein–Uhlenbeck input started at `0` with
rate `1 / τ`, noise amplitude `σ / √τ` and continuous paths, `1 / φ(μ, σ) - t_ref` is the mean
firing time from the reset potential to the threshold; `φ` is positive, at most `1 / t_ref` when
`t_ref > 0`, and strictly increasing in `μ`; and the self-consistent rates of a network of
populations are the rates at which every population's stationary profile is normalized in this
way, and, for time constants `τ_i > 0`, the fixed points of its relaxation dynamics.

The mean firing time follows from the Siegert formula
`WantedExt.Biology.Neuroscience.SiegertFormulaWanted.integral_firingTime`. The other parts follow
from results proved in `Domains.Biology.Neuroscience.RicciardiTransfer`, including the mass of the
stationary profile `WantedExt.Biology.PopulationFokkerPlanckWanted.stationaryProfile`.
-/

public section

namespace WantedExt.Biology.Neuroscience.RicciardiTransferWanted

open MeasureTheory Real Set
open scoped NNReal
open Domains.Biology.Neuroscience.RicciardiTransfer
open WantedExt.Biology.Neuroscience.SiegertFormulaWanted
open WantedExt.Biology.PopulationFokkerPlanckWanted (stationaryProfile)

/-- **Ricciardi transfer function and self-consistent population rates.** Let a population of
leaky integrate-and-fire neurons have time constant $\tau > 0$, leak potential $V_L$, threshold
$\theta$, reset potential $V_r < \theta$ and refractory period $t_{\mathrm{ref}} \ge 0$, let it
receive Ornstein–Uhlenbeck input with constant mean $\mu$ and noise intensity $\sigma > 0$, and let

$$
\phi(\mu, \sigma) = \Big[t_{\mathrm{ref}} + \tau \sqrt{\pi}
\int_{(V_r - V_L - \mu)/\sigma}^{(\theta - V_L - \mu)/\sigma}
e^{u^2} \big(1 + \operatorname{erf}(u)\big)\, du\Big]^{-1}
$$

be its Ricciardi transfer function, where
$\operatorname{erf}(u) = \frac{2}{\sqrt{\pi}} \int_0^u e^{-s^2}\, ds$ is the error function. The
repository page states the following.

1. The stationary population firing rate is $\phi(\mu, \sigma)$: for every real $q$, let $p_q$ be
   the stationary profile of the Fokker–Planck description with rate $q$, that is,
   $p_q(v) = \frac{2 q \tau}{\sigma} e^{-x^2} \int_x^y H(u - r)\, e^{u^2}\, du$ with
   $x = (v - V_L - \mu)/\sigma$, $y = (\theta - V_L - \mu)/\sigma$,
   $r = (V_r - V_L - \mu)/\sigma$ and $H$ the Heaviside step with $H(0) = 1$; then the active
   and refractory masses satisfy $\int_{-\infty}^{\theta} p_q(v)\, dv + q\, t_{\mathrm{ref}} = 1$
   exactly when $q = \phi(\mu, \sigma)$. Stating the stationary rate through this normalization
   of the Fokker–Planck description is introduced here.
2. $1/\phi(\mu, \sigma) - t_{\mathrm{ref}}$ is the mean first-passage time from $V_r$ to $\theta$
   given by Siegert's formula: let $X$ be an Ornstein–Uhlenbeck process started at $0$ with rate
   $1/\tau$ and noise amplitude $\sigma/\sqrt{\tau}$ under a probability measure, every path of
   which is continuous, and let $T$ be the first time $t \ge 0$ at which the membrane voltage
   $V(t) = V_L + \mu + (V_r - V_L - \mu) e^{-t/\tau} + X(t)$ reaches $\theta$; then $T$ is
   almost surely finite, its finite value is integrable, and its mean is
   $1/\phi(\mu, \sigma) - t_{\mathrm{ref}}$.
3. $\phi(\mu, \sigma) > 0$, and $\phi(\mu, \sigma) \le 1/t_{\mathrm{ref}}$ when
   $t_{\mathrm{ref}} > 0$.
4. For every $\sigma > 0$, $\phi(\mu, \sigma)$ is strictly increasing in $\mu$.
5. Let a network be partitioned into $P$ populations of such neurons, where population $i$
   receives input of mean $\mu_i(Q)$ and noise intensity $\sigma_i(Q) > 0$ that depend on the
   vector $Q = (Q_1, \dots, Q_P)$ of population rates, and let $\tau_1, \dots, \tau_P > 0$. The
   stationary rates are the solutions of the self-consistency equations
   $Q_i = \phi(\mu_i(Q), \sigma_i(Q))$, $i = 1, \dots, P$: $Q$ solves them exactly when, for
   every $i$, the stationary profile with rate $Q_i$ and input statistics $\mu_i(Q)$ and
   $\sigma_i(Q)$ and the refractory mass $Q_i\, t_{\mathrm{ref}}$ add up to one, as in item 1.
   These solutions are exactly the fixed points of the relaxation dynamics
   $\tau_i \dot Q_i = -Q_i + \phi(\mu_i(Q), \sigma_i(Q))$: $Q$ solves the self-consistency
   equations exactly when the right-hand side
   $\big(-Q_i + \phi(\mu_i(Q), \sigma_i(Q))\big)/\tau_i$ of that system, written as
   $\dot Q = F(Q)$, vanishes at $Q$, and equivalently exactly when the constant path at $Q$
   solves the relaxation dynamics.

Item 5 does not require the neurons to fire independently: the input statistics $\mu_i$ and
$\sigma_i$ are arbitrary functions of $Q$.

Source: as stated on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`fokker-planck-population-density-of-integrate-and-fire-neurons/`
`ricciardi-transfer-function-and-self-consistent-population-rates.md`,
which credits [G. Deco, V. K. Jirsa, P. A. Robinson, M. Breakspear and K. Friston, *The dynamic
brain: from spiking neurons to neural masses and cortical fields* (section "The mean-field model"
(Equations 29–33))][deco2008dynamic] (not read; unverified) and [N. Brunel and V. Hakim, *Fast
global oscillations in networks of integrate-and-fire neurons with low firing
rates*][brunel1999fast] (not read; unverified). -/
public theorem_wanted ricciardi_transferFunction {Ω : Type*} [MeasurableSpace Ω]
    (n : LIFNeuron) :
    (∀ (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) (q : ℝ),
      (∫ v in Iio n.θ, stationaryProfile n.τ n.VL n.θ n.Vr μ σ q v) + q * n.tref = 1 ↔
        q = transferFunction n μ σ) ∧
    (∀ (μ : ℝ) (σ : {σ : ℝ // 0 < σ}) (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℝ≥0 → Ω → ℝ),
        ProbabilityTheory.IsOrnsteinUhlenbeckFromZero (1 / n.τ) (σ / √n.τ) X Pr →
        (∀ ω, Continuous fun t => X t ω) →
        (∀ᵐ ω ∂Pr, firingTime n.τ (n.VL + μ) n.Vr n.θ X ω ≠ ⊤) ∧
          Integrable (firingTimeValue n.τ (n.VL + μ) n.Vr n.θ X) Pr ∧
          ∫ ω, firingTimeValue n.τ (n.VL + μ) n.Vr n.θ X ω ∂Pr =
            (transferFunction n μ σ)⁻¹ - n.tref) ∧
    (∀ (μ : ℝ) (σ : {σ : ℝ // 0 < σ}), 0 < transferFunction n μ σ) ∧
    (0 < n.tref → ∀ (μ : ℝ) (σ : {σ : ℝ // 0 < σ}), transferFunction n μ σ ≤ n.tref⁻¹) ∧
    (∀ σ : {σ : ℝ // 0 < σ}, StrictMono fun μ => transferFunction n μ σ) ∧
    (∀ (P : ℕ) (μ : Fin P → (Fin P → ℝ) → ℝ) (σ : Fin P → (Fin P → ℝ) → {σ : ℝ // 0 < σ})
        (τ : Fin P → {τ : ℝ // 0 < τ}) (Q : Fin P → ℝ),
        (IsSelfConsistent n μ σ Q ↔ ∀ i, (∫ v in Iio n.θ,
            stationaryProfile n.τ n.VL n.θ n.Vr (μ i Q) (σ i Q) (Q i) v) + Q i * n.tref = 1) ∧
          (IsSelfConsistent n μ σ Q ↔ relaxationField n μ σ τ Q = 0) ∧
          (IsSelfConsistent n μ σ Q ↔
            ∀ t : ℝ, HasDerivAt (fun _ : ℝ => Q) (relaxationField n μ σ τ Q) t))

end WantedExt.Biology.Neuroscience.RicciardiTransferWanted
