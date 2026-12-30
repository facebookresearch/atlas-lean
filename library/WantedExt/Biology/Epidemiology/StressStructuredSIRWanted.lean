/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.StressStructuredSIR
public import MathlibExt.Analysis.ODE.LocalExponentialStability

/-!
# Stability of the disease-free equilibrium of the stress-structured SIR model

* `diseaseFree_stability`: the statement that, for $\Lambda > 0$, $\mu > 0$ and nonnegative other
  parameters, the disease-free equilibrium of the stress-structured SIR model
  (`Domains.Biology.Epidemiology.StressStructuredSIR.field`) attracts every solution from a
  nonnegative state and is stable for such solutions when $\mathcal R_0 < 1$, and is unstable for
  them when $\mathcal R_0 > 1$.
-/

public section

namespace WantedExt.Biology.Epidemiology.StressStructuredSIRWanted

open Domains.Biology.Epidemiology.StressStructuredSIR (field)
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology

/-- **Stability of the disease-free equilibrium of the stress-structured SIR model.**
In the stress-structured SIR model, hosts enter the normal susceptible class $S_N$ at rate
$\Lambda$ and move to the stressed susceptible class $S_S$ at rate $\alpha$, and hosts of every
class die at the natural death rate $\mu$. A susceptible host is infected at rate
$\lambda = \beta_N I_N + \beta_S I_S$ and enters the infected class $I_N$ or $I_S$ of its own
state. An infected host of class $I_j$, $j \in \{N, S\}$, recovers into the class $R$ at rate
$\gamma_j$ and dies of the disease at rate $d_j$, so that it leaves $I_j$ at rate
$\nu_j = \gamma_j + \mu + d_j$:

$$\dot S_N = \Lambda - (\alpha + \lambda + \mu) S_N, \qquad
\dot S_S = \alpha S_N - (\lambda + \mu) S_S, \qquad \dot I_N = \lambda S_N - \nu_N I_N,$$

$$\dot I_S = \lambda S_S - \nu_S I_S, \qquad \dot R = \gamma_N I_N + \gamma_S I_S - \mu R.$$

A state is $x = (S_N, S_S, I_N, I_S, R) \in \mathbb R^5$, and a solution is a function
$x : \mathbb R \to \mathbb R^5$ that is differentiable at every time $t \ge 0$ with derivative the
right-hand side at $x(t)$. Let $\Lambda > 0$ and $\mu > 0$, let $\alpha$, $\beta_N$, $\beta_S$,
$\gamma_N$, $\gamma_S$, $d_N$, $d_S$ be nonnegative, let
$x_0 = (S_N^0, S_S^0, 0, 0, 0)$ with $S_N^0 = \Lambda / (\alpha + \mu)$ and
$S_S^0 = \alpha \Lambda / (\mu (\alpha + \mu))$ be the disease-free equilibrium, and let
$\mathcal R_0 = \beta_N S_N^0 / \nu_N + \beta_S S_S^0 / \nu_S$. Distances are in the maximum
norm of $\mathbb R^5$.

The source's Proposition 3 (not read; unverified), as the page credits it, states that in the
biologically feasible region the disease-free equilibrium is globally asymptotically stable when
$\mathcal R_0 < 1$ and unstable when $\mathcal R_0 > 1$. This statement reads that claim for
solutions whose initial state has nonnegative coordinates:

1. if $\mathcal R_0 < 1$, then for every $\varepsilon > 0$ there is $r > 0$ such that every such
   solution with $\|x(0) - x_0\| < r$ satisfies $\|x(t) - x_0\| < \varepsilon$ for all $t \ge 0$,
   and every such solution tends to $x_0$ as $t \to \infty$;
2. if $\mathcal R_0 > 1$, then there is $\varepsilon > 0$ such that for every $r > 0$ some such
   solution with $\|x(0) - x_0\| < r$ has $\|x(t) - x_0\| \ge \varepsilon$ at some time $t \ge 0$.

Reading the feasible region as the states with nonnegative coordinates is introduced here.

Source: as stated on the repository page [Stress-structured SIR model and outbreak
probability](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stress-structured-epidemic-models/stress-structured-sir-model-and-outbreak-probability.md),
which credits [C. Djuikem and J. Arino, *Deterministic and stochastic infection dynamics in a
population subject to stress* (Proposition 3)][djuikem2026deterministic] (not read; unverified). -/
theorem_wanted diseaseFree_stability {Λ α μ βN βS γN γS dN dS : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ)
    (hα : 0 ≤ α) (hβN : 0 ≤ βN) (hβS : 0 ≤ βS) (hγN : 0 ≤ γN) (hγS : 0 ≤ γS) (hdN : 0 ≤ dN)
    (hdS : 0 ≤ dS) :
    let x₀ : Fin 5 → ℝ := ![Λ / (α + μ), α * Λ / (μ * (α + μ)), 0, 0, 0]
    let R₀ := βN * (Λ / (α + μ)) / (γN + μ + dN) +
      βS * (α * Λ / (μ * (α + μ))) / (γS + μ + dS)
    (R₀ < 1 →
      (∀ ε > 0, ∃ r > 0, ∀ x : ℝ → Fin 5 → ℝ,
        IsForwardSolution (field Λ α μ βN βS γN γS dN dS) x → (∀ j, 0 ≤ x 0 j) →
          ‖x 0 - x₀‖ < r → ∀ t, 0 ≤ t → ‖x t - x₀‖ < ε) ∧
      ∀ x : ℝ → Fin 5 → ℝ, IsForwardSolution (field Λ α μ βN βS γN γS dN dS) x →
        (∀ j, 0 ≤ x 0 j) → Tendsto x atTop (𝓝 x₀)) ∧
    (1 < R₀ → ∃ ε > 0, ∀ r > 0, ∃ x : ℝ → Fin 5 → ℝ,
      IsForwardSolution (field Λ α μ βN βS γN γS dN dS) x ∧ (∀ j, 0 ≤ x 0 j) ∧
        ‖x 0 - x₀‖ < r ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - x₀‖)

end WantedExt.Biology.Epidemiology.StressStructuredSIRWanted
