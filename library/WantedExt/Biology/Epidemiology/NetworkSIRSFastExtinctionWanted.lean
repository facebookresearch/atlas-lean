/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fast extinction of the Markovian network SIRS epidemic

On a finite connected graph with adjacency spectral radius `λ₁`, run the Markovian SIRS epidemic
of `Domains.Biology.Epidemiology.NetworkSIRSMarkovChain`. The module states that the chain
reaches the infection-free configurations almost surely when the recovery rate `δ` is positive,
and three bounds recorded on the repository page for infection rate `β`, recovery rate `δ`,
loss-of-immunity rate `γ` and no vaccination: the probability that some vertex is still infected at
time `t` decays like `exp ((β λ₁ - δ) t)`, the mean hitting time of the infection-free
configurations is at most `(log N + 1) / (δ - β λ₁)` when `β λ₁ < δ`, and the probability of not
being in the all-susceptible configuration decays like `exp (max (β λ₁ - δ) (-γ) t)` when
moreover `-γ` is not an eigenvalue of `β A - δ I`.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NetworkSIRSMarkovChain
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NetworkSIRSFastExtinctionWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Epidemiology.NetworkSIRSMarkovChain
open WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted (adjSpectralRadius)
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The network SIRS epidemic reaches the infection-free configurations.** Let $G$ be a finite
connected graph, and run the network SIRS epidemic with rates $\beta, \gamma, \sigma \geq 0$ and
$\delta > 0$ from any configuration $X_0$. The repository page states that the chain enters the
infection-free configurations (no vertex infected) in finite time almost surely. Taking
$\delta > 0$ and the other rates nonnegative is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, The Exact
Model)][ottaviano2019sirs] (not read; unverified). -/
theorem_wanted ae_hittingTime_infectionFree_lt_top (G : SimpleGraph V) (hG : G.Connected)
    {β δ γ σ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (X₀ : V → Fin 3) :
    ∀ᵐ ω ∂(ctmcInputMeasure (isRateMatrix_sirsRateMatrix G hβ hδ.le hγ hσ)),
      ctmcHittingTime (sirsRateMatrix G β δ γ σ) X₀ {x | ∀ i, x i ≠ 1} ω < ∞

/-- **Fast extinction of the network SIRS epidemic, persistence bound.** Let $G$ be a finite
connected graph on $N$ vertices with adjacency spectral radius $\lambda_1$, and run the network
SIRS epidemic without vaccination ($\sigma = 0$), with nonnegative rates $\beta$, $\delta$,
$\gamma$, from the configuration $X_0$. The repository page states that for every $t \geq 0$ the
probability that some vertex is infected at time $t$ is at most
$\sqrt{N \, \lvert\{i : X_0(i) = 1\}\rvert} \, e^{(\beta \lambda_1 - \delta) t}$. Taking the rates
nonnegative is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, the proposition bounding the
persistence probability)][ottaviano2019sirs] (not read; unverified). -/
theorem_wanted prob_exists_infected_le (G : SimpleGraph V) (hG : G.Connected) {β δ γ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (X₀ : V → Fin 3) (t : ℝ≥0) :
    (ctmcInputMeasure (isRateMatrix_sirsRateMatrix G hβ hδ hγ le_rfl)).real
        {ω | ∃ i, ctmcPath (sirsRateMatrix G β δ γ 0) X₀ ω t i = 1} ≤
      Real.sqrt (Fintype.card V * (univ.filter fun i => X₀ i = 1).card) *
        Real.exp ((β * adjSpectralRadius G - δ) * t)

/-- **Fast extinction of the network SIRS epidemic, mean extinction time.** Let $G$ be a finite
connected graph on $N$ vertices with adjacency spectral radius $\lambda_1$, and run the network
SIRS epidemic without vaccination ($\sigma = 0$), with nonnegative rates $\beta$, $\delta$,
$\gamma$ such that $\beta \lambda_1 < \delta$, from any configuration $X_0$. The repository page
states that the expected hitting time of the infection-free configurations (no vertex infected) is
at most $(\log N + 1) / (\delta - \beta \lambda_1)$. Reading the page's
$\beta / \delta < 1 / \lambda_1$ as $\beta \lambda_1 < \delta$, and taking $\sigma = 0$ as in the
persistence bound, are introduced here. Taking the rates nonnegative is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, the corollary on the mean
hitting time of the final set)][ottaviano2019sirs] (not read; unverified). -/
theorem_wanted lintegral_hittingTime_infectionFree_le (G : SimpleGraph V) (hG : G.Connected)
    {β δ γ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hρ : β * adjSpectralRadius G < δ)
    (X₀ : V → Fin 3) :
    ∫⁻ ω, ctmcHittingTime (sirsRateMatrix G β δ γ 0) X₀ {x | ∀ i, x i ≠ 1} ω
        ∂(ctmcInputMeasure (isRateMatrix_sirsRateMatrix G hβ hδ hγ le_rfl)) ≤
      ENNReal.ofReal ((Real.log (Fintype.card V) + 1) / (δ - β * adjSpectralRadius G))

open Classical in
/-- **Fast extinction of the network SIRS epidemic, absorption bound.** Let $G$ be a finite
connected graph on $N$ vertices with adjacency matrix $A$ and adjacency spectral radius
$\lambda_1$, and let $\beta$, $\delta$, $\gamma$ be nonnegative rates with
$\beta \lambda_1 < \delta$ such that $-\gamma$ is not an eigenvalue of $\beta A - \delta I$. The
repository page states that there is a constant $C > 0$, depending only on $G$, $\beta$, $\delta$
and $\gamma$, such that for the network SIRS epidemic without vaccination ($\sigma = 0$), from any
configuration $X_0$ and at every time $t \geq 0$, the probability that the configuration is not
the all-susceptible one is at most
$C \sqrt{N \, \lvert\{i : X_0(i) \neq 0\}\rvert} \, e^{\max(\beta \lambda_1 - \delta, -\gamma) t}$.
Reading the page's "moreover" as the hypotheses $\sigma = 0$ and $\beta \lambda_1 < \delta$ of the
mean extinction time bound is introduced here. Taking the rates nonnegative is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, the proposition on the time to
the absorbing state)][ottaviano2019sirs] (not read; unverified). -/
theorem_wanted exists_prob_ne_allSusceptible_le (G : SimpleGraph V) (hG : G.Connected)
    {β δ γ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hρ : β * adjSpectralRadius G < δ)
    (hspec : ¬ Module.End.HasEigenvalue
      (Matrix.toLin' (β • G.adjMatrix ℝ - δ • (1 : Matrix V V ℝ))) (-γ)) :
    ∃ C > 0, ∀ (X₀ : V → Fin 3) (t : ℝ≥0),
      (ctmcInputMeasure (isRateMatrix_sirsRateMatrix G hβ hδ hγ le_rfl)).real
          {ω | ctmcPath (sirsRateMatrix G β δ γ 0) X₀ ω t ≠ fun _ => 0} ≤
        C * Real.sqrt (Fintype.card V * (univ.filter fun i => X₀ i ≠ 0).card) *
          Real.exp (max (β * adjSpectralRadius G - δ) (-γ) * t)

end WantedExt.Biology.Epidemiology.NetworkSIRSFastExtinctionWanted
