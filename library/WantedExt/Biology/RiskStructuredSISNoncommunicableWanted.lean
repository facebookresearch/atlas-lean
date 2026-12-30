/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.RiskStructuredSISNoncommunicableWanted

open Filter Topology

/-- **Compartment state.** A state of the model is a point $(S, W, I)$ of $\mathbb{R}^3$:
healthy susceptibles $S$, weakened susceptibles $W$ and infecteds $I$. -/
abbrev State := Fin 3 → ℝ

/-- **Model parameters.** The rates $a$ and $b$ at which healthy susceptibles develop the
non-communicable condition and weakened susceptibles return; the transmission coefficients
$\beta_S$ and $\beta_W$ of the two susceptible groups; the recovery rates $\gamma_S$ and
$\gamma_W$ into the two groups; and the total population $N$. -/
structure Params where
  a : ℝ
  b : ℝ
  βS : ℝ
  βW : ℝ
  γS : ℝ
  γW : ℝ
  N : ℝ

/-- **Positive parameters.** Each of $a$, $b$, $\beta_S$, $\beta_W$, $\gamma_S$, $\gamma_W$
and $N$ is strictly positive. -/
def Params.Positive (p : Params) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.βS ∧ 0 < p.βW ∧ 0 < p.γS ∧ 0 < p.γW ∧ 0 < p.N

/-- **Vector field.** The right-hand side of the model at $(S, W, I)$:
$S' = -aS + bW - \beta_S S I + \gamma_S I$,
$W' = aS - bW - \beta_W W I + \gamma_W I$ and
$I' = \beta_S S I + \beta_W W I - \gamma I$ with $\gamma = \gamma_S + \gamma_W$. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![-p.a * x 0 + p.b * x 1 - p.βS * x 0 * x 2 + p.γS * x 2,
    p.a * x 0 - p.b * x 1 - p.βW * x 1 * x 2 + p.γW * x 2,
    p.βS * x 0 * x 2 + p.βW * x 1 * x 2 - (p.γS + p.γW) * x 2]

/-- **Disease-free equilibrium.** The state $E_0^* = (bN/(a+b), aN/(a+b), 0)$. -/
noncomputable def diseaseFree (p : Params) : State :=
  ![p.b / (p.a + p.b) * p.N, p.a / (p.a + p.b) * p.N, 0]

/-- **Basic reproduction number.**
$R_0 = (b\beta_S + a\beta_W)N/((a+b)(\gamma_S + \gamma_W))$. -/
noncomputable def R0 (p : Params) : ℝ :=
  (p.b * p.βS + p.a * p.βW) / ((p.a + p.b) * (p.γS + p.γW)) * p.N

/-- **Nonnegative states.** The states with $S \geq 0$, $W \geq 0$ and $I \geq 0$. -/
def nonnegative : Set State := {x | ∀ i, 0 ≤ x i}

/-- **Total population.** The sum $S + W + I$ of the three compartments. -/
def totalPopulation (x : State) : ℝ := x 0 + x 1 + x 2

/-- **Feasible region.** The nonnegative states whose compartments sum to $N$. -/
def feasibleRegion (p : Params) : Set State :=
  {x | x ∈ nonnegative ∧ totalPopulation x = p.N}

/-- **Forward solution.** A curve $x$ with $x'(t)$ given by the vector field at $x(t)$ for
every $t \geq 0$, the derivative taken within $[0, \infty)$, so one-sided at $0$. -/
def ForwardSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0)

/-- **Lyapunov stability.** A state $e$ is Lyapunov stable relative to $D$ when for every
$\varepsilon > 0$ there is $\delta > 0$ such that every forward solution $x$ with $x(0)$
in $D$ at distance less than $\delta$ from $e$ stays at distance less than $\varepsilon$
from $e$ for all $t \geq 0$. -/
def LyapunovStable (p : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ D →
    dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- **Local asymptotic stability.** A state $e$ is locally asymptotically stable relative to
$D$ when it is Lyapunov stable relative to $D$ and there is $\delta > 0$ such that every
$x_0$ in $D$ at distance less than $\delta$ from $e$ starts a forward solution, and every
forward solution starting at such an $x_0$ tends to $e$. -/
def LocallyAsymptoticallyStable (p : Params) (D : Set State) (e : State) : Prop :=
  LyapunovStable p D e ∧
    ∃ δ > 0, ∀ x₀ ∈ D, dist x₀ e < δ →
      (∃ x : ℝ → State, ForwardSolution p x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → State, ForwardSolution p x → x 0 = x₀ → Tendsto x atTop (𝓝 e)

/-- **Threshold of the risk-structured SIS model with a non-communicable disease state.**
For strictly positive parameters, the total population $S + W + I$ is constant along every
forward solution; every forward solution starting in the non-negative cone stays in it and
is bounded; the disease-free state $E_0^* = (bN/(a+b), aN/(a+b), 0)$ lies in the feasible
region and is the only equilibrium there with no infecteds; and with
$R_0 = (b\beta_S + a\beta_W)N/((a+b)(\gamma_S + \gamma_W))$, the state $E_0^*$ is locally
asymptotically stable relative to the feasible region when $R_0 < 1$ and is not Lyapunov
stable relative to it when $R_0 > 1$.

Source: M. Marvá, E. Venturino and M.C. Vera, "A Minimal Model Coupling Communicable and
Non-Communicable Diseases", Mathematical Modelling of Natural Phenomena 18 (2023), 23,
https://doi.org/10.1051/mmnp/2023026. Preprint version: arXiv:2303.15928 (2023), Section 2
(system (eq:model), Eqs. (eq:SIS), (eq:R0sis)), Section 3 (Propositions 1–2, Eqs. (eq:W0),
(eq:r0)), https://doi.org/10.48550/arXiv.2303.15928. The source states the two stability
cases of its Proposition 2 in reversed order; the statement here gives the corrected
direction, with stability relative to the constant-population feasible region. -/
theorem_wanted diseaseFree_threshold (p : Params) (hp : p.Positive) :
    (∀ x : ℝ → State, ForwardSolution p x →
      ∀ t, 0 ≤ t → totalPopulation (x t) = totalPopulation (x 0)) ∧
    (∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ nonnegative →
      ∀ t, 0 ≤ t → x t ∈ nonnegative) ∧
    (∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ nonnegative →
      Bornology.IsBounded (x '' Set.Ici 0)) ∧
    diseaseFree p ∈ feasibleRegion p ∧
    field p (diseaseFree p) = 0 ∧
    (∀ e ∈ feasibleRegion p, e 2 = 0 → field p e = 0 → e = diseaseFree p) ∧
    (R0 p < 1 → LocallyAsymptoticallyStable p (feasibleRegion p) (diseaseFree p)) ∧
    (1 < R0 p → ¬ LyapunovStable p (feasibleRegion p) (diseaseFree p))

end WantedExt.Biology.RiskStructuredSISNoncommunicableWanted
