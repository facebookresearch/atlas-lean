/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-!
# Moment bounds and the mean-square mean-field limit of the SIS epidemic

Armbruster and Beck study the stochastic SIS (logistic) epidemic on the
complete graph with `n` nodes, in which each infected node infects each
susceptible neighbour at rate `τ / n` and recovers at rate `γ`, and compare
the infected fraction `iₙ(t) = Iₙ(t) / n` with the solution `y` of the
mean-field logistic equation `y' = τ y (1 - y) - γ y`. Their Theorem 1 bounds
the first two moments of `iₙ(t)` between the solution `(z₁ₙ, z₂ₙ)` of a closed
two-dimensional system and the mean-field solution, and asserts that `iₙ`
converges to `y` uniformly in mean square on every finite interval; Section 3
proves both, through the convergence of the moment system.

The process is the continuous-time Markov chain of `sisRateMatrix` on the
complete graph `⊤` with infection rate `τ / n` and recovery rate `γ`: the
state is the set of infected nodes, a node `i` outside the set becomes
infected at rate `(τ / n) · #{j ∈ S | j ~ i}`, which on the complete graph is
`(τ / n) · |S|`, and a node inside it recovers at rate `γ`. The initial set is
deterministic with `|S₀| = u n`, the page's `iₙ(0) = u`. Expectations are
integrals against `ctmcInputMeasure`, the law of the step sequence driving the
chain.

The hypotheses on `y`, `z₁` and `z₂` are the page's initial value problems on
`[0, ∞)`, written with `HasDerivWithinAt` on `Set.Ici t`: the logistic
equation has solutions that blow up in finite negative time, so demanding the
equations on all of `ℝ` would make the statements vacuous for many admissible
`u`, while the source works on `0 ≤ t ≤ T`. The power `z₂ ^ (3/2)` is the real
power, which is where the source's Jensen-type closure `E[i³] ≥ E[i²]^(3/2)`
puts it.

One deviation from the page, reported in the pull request and in the
page-problem issue it links: the page's lower bound `E[iₙ(t)²] ≥ z₁ₙ(t)²` is
false where `z₁ₙ` is negative — with `u = 0` and `τ > 0` the epidemic stays
empty while `z₁ₙ` becomes negative immediately, and with `u = 1/2`, `τ = 3`,
`γ = 1`, `n = 10` at `t = 2` the square of `z₁ₙ` exceeds the second moment.
The source's Jensen step gives the bound for nonnegative `z₁ₙ`, so the
statement below uses `max (z₁ t) 0 ^ 2`. The page's initial condition
`iₙ(0) = u` for all `n` also forces `u ∈ {0, 1}` when read as `|S₀ⁿ| = u n`
for every `n`, so in the mean-square statement it is a hypothesis on the
tail, inside the conclusion.

Sources: Benjamin Armbruster and Ekkehard Beck, "An elementary proof of
convergence to the mean-field equations for an epidemic model", IMA Journal of
Applied Mathematics 82(1) (2017), 152-157,
https://doi.org/10.1093/imamat/hxw010; read in arXiv:1501.03250v4, whose
numbering the page uses: Theorem 1 in Section 2, with its proof and the
convergence of the moment system in Section 3,
https://doi.org/10.48550/arXiv.1501.03250.
-/

namespace WantedExt.Biology.Epidemiology.CompleteGraphSISMeanFieldWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
open scoped NNReal ENNReal

/-- The rate matrix of the stochastic SIS epidemic on the complete graph with
`n` nodes, infection rate `τ / n` across each susceptible-infected pair and
recovery rate `γ`. -/
noncomputable def completeSISRateMatrix (n : ℕ) (τ γ : ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  sisRateMatrix (⊤ : SimpleGraph (Fin n)) (τ / n) γ

/-- The infected fraction `iₙ(t) = Iₙ(t) / n` of the SIS epidemic on the
complete graph with `n` nodes started from the set `S₀`, along the path driven
by the step sequence `ω`. -/
noncomputable def infectedFraction (n : ℕ) (τ γ : ℝ) (S₀ : Finset (Fin n))
    (ω : ℕ → (Finset (Fin n) → Finset (Fin n)) × ℝ) (t : ℝ≥0) : ℝ :=
  ((ctmcPath (completeSISRateMatrix n τ γ) S₀ ω t).card : ℝ) / n

/-- `y` solves the mean-field (logistic) equation `y' = τ y (1 - y) - γ y` on
`[0, ∞)` with `y 0 = u`. -/
def IsMeanFieldSolution (τ γ u : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = u ∧ ContinuousOn y (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt y (τ * y t * (1 - y t) - γ * y t) (Set.Ici t) t

/-- `(z₁, z₂)` solves the closed moment system of the page at population size
`n` on `[0, ∞)`: `z₁' = τ (z₁ - z₂) - γ z₁`,
`z₂' = 2 τ (z₂ - z₂ ^ (3/2)) - 2 γ z₂ + (τ + γ) / n`, started at `z₁ 0 = u`
and `z₂ 0 = u²`. -/
def IsMomentSystemSolution (n : ℕ) (τ γ u : ℝ) (z₁ z₂ : ℝ → ℝ) : Prop :=
  z₁ 0 = u ∧ z₂ 0 = u ^ 2 ∧
    ContinuousOn z₁ (Set.Ici 0) ∧ ContinuousOn z₂ (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt z₁ (τ * (z₁ t - z₂ t) - γ * z₁ t) (Set.Ici t) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt z₂
        (2 * τ * (z₂ t - z₂ t ^ ((3 : ℝ) / 2)) - 2 * γ * z₂ t + (τ + γ) / n)
        (Set.Ici t) t)

/-- **Moment bounds for the stochastic SIS epidemic** (Armbruster and Beck,
Theorem 1). On the complete graph with `n` nodes, with infection rate `τ / n`,
recovery rate `γ` and a deterministic initial set of `u n` infected nodes, the
mean-field solution `y` bounds the expected infected fraction from above, the
first component `z₁` of the moment system bounds it from below, and the second
moment lies between `max z₁ 0 ^ 2` and `z₂`, at every time `t ≥ 0`. The page's
`z₁²` lower bound holds in this form: the source's Jensen step needs a
nonnegative `z₁`, and the bound fails where `z₁` is negative.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Theorem 1 (Section 2 of arXiv:1501.03250v4, proved in Section 3). -/
theorem_wanted expectation_mem_Icc (n : ℕ) (hn : 0 < n) (τ γ u : ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (S₀ : Finset (Fin n))
    (hS₀ : (S₀.card : ℝ) = u * n)
    (hQ : IsRateMatrix (completeSISRateMatrix n τ γ))
    (y z₁ z₂ : ℝ → ℝ) (hy : IsMeanFieldSolution τ γ u y)
    (hz : IsMomentSystemSolution n τ γ u z₁ z₂) (t : ℝ≥0) :
    z₁ (t : ℝ) ≤ ∫ ω, infectedFraction n τ γ S₀ ω t ∂(ctmcInputMeasure hQ) ∧
      ∫ ω, infectedFraction n τ γ S₀ ω t ∂(ctmcInputMeasure hQ) ≤ y (t : ℝ) ∧
      max (z₁ (t : ℝ)) 0 ^ 2 ≤
        ∫ ω, infectedFraction n τ γ S₀ ω t ^ 2 ∂(ctmcInputMeasure hQ) ∧
      ∫ ω, infectedFraction n τ γ S₀ ω t ^ 2 ∂(ctmcInputMeasure hQ) ≤ z₂ (t : ℝ)

/-- **The moment system converges to the mean-field solution** (Armbruster and
Beck, Theorem 1, proved in Section 3). As the population size grows, the
solutions of the closed moment system converge to the mean-field solution and
its square, uniformly on every compact time interval.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Theorem 1 (Section 2 of arXiv:1501.03250v4), proved in Section 3. -/
theorem_wanted tendstoUniformlyOn_momentSystem (τ γ u T : ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hT : 0 ≤ T) (y : ℝ → ℝ)
    (hy : IsMeanFieldSolution τ γ u y) (z₁ z₂ : ℕ → ℝ → ℝ)
    (hz : ∀ n, 0 < n → IsMomentSystemSolution n τ γ u (z₁ n) (z₂ n)) :
    TendstoUniformlyOn z₁ y atTop (Set.Icc 0 T) ∧
      TendstoUniformlyOn z₂ (fun t => y t ^ 2) atTop (Set.Icc 0 T)

/-- **Mean-square convergence to the mean-field limit** (Armbruster and Beck,
Theorem 1, proved in Section 3). With `u n` nodes infected at time `0`, the
infected fraction of the stochastic SIS epidemic on the complete graph
converges to the mean-field solution uniformly in mean square on every finite
interval `[0, T]`: `sup_{t ≤ T} E[|iₙ(t) - y(t)|²] → 0` as `n → ∞`. The
initial condition sits inside the conclusion, since `|S₀ⁿ| = u n` for every
`n` would force `u ∈ {0, 1}`.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Theorem 1 (Section 2 of arXiv:1501.03250v4), proved in Section 3. -/
theorem_wanted tendsto_meanSquare_zero (τ γ u : ℝ) (T : ℝ≥0) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (y : ℝ → ℝ)
    (hy : IsMeanFieldSolution τ γ u y) (S₀ : ∀ n : ℕ, Finset (Fin n))
    (hQ : ∀ n : ℕ, IsRateMatrix (completeSISRateMatrix n τ γ)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((S₀ n).card : ℝ) = u * n → ∀ t ≤ T,
      ∫ ω, (infectedFraction n τ γ (S₀ n) ω t - y (t : ℝ)) ^ 2
        ∂(ctmcInputMeasure (hQ n)) < ε

end WantedExt.Biology.Epidemiology.CompleteGraphSISMeanFieldWanted
