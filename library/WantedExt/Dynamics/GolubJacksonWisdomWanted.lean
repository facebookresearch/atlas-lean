/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Networks.DeGroot
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Dynamics.GolubJacksonWisdomWanted

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

-- Identify the stationary weighted average with the existing DeGroot consensus limit.
private theorem tendsto_opinion_consensus (n : ℕ)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : T ∈ Matrix.rowStochastic ℝ (Fin (n + 1))) (hprim : T.IsPrimitive)
    (π x : Fin (n + 1) → ℝ) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ1 : ∑ i, π i = 1) (hstat : π ᵥ* T = π) :
    Tendsto (MathlibExt.Probability.Networks.degrootOpinion T x) atTop
      (nhds (fun _ => π ⬝ᵥ x)) := by
  exact MathlibExt.Probability.Networks.tendsto_degrootOpinion_consensus
    hT hprim hπ0 hπ1 hstat x

/-- **Golub–Jackson wisdom of crowds in DeGroot learning.** For each $n \in \mathbb{N}$,
let $T^{(n)}$ be a primitive row-stochastic real matrix on $n+1$ agents, and let
$\pi^{(n)}$ be a stationary probability vector, so $\pi_i^{(n)} \ge 0$,
$\sum_i \pi_i^{(n)} = 1$ and $(\pi^{(n)})^{\mathsf T} T^{(n)} = (\pi^{(n)})^{\mathsf T}$.
On a common probability space, let the signals $x_i^{(n)}$ be measurable and, for each $n$,
independent across agents, with values in $[0,1]$ almost surely and common mean $\mu$.
Assume uniform variance bounds $0 < c \le \operatorname{Var}(x_i^{(n)}) \le C$ for every
$n,i$, where $c,C$ are real constants. Then the DeGroot consensus limits
$\pi^{(n)} \cdot x^{(n)}$ converge to $\mu$ in probability if and only if
$\max_i \pi_i^{(n)} \to 0$ as $n \to \infty$.
The variance lower bound is uniform over both the networks and their agents.

Source: B. Golub and M. O. Jackson,
["Naive learning in social networks and the wisdom of crowds"](https://doi.org/10.1257/mic.2.1.112),
American Economic Journal: Microeconomics 2 (2010), no. 1, 112–149,
Proposition 1, Lemma 1, and Proposition 2. -/
public theorem_wanted degroot_consensus_tendstoInMeasure_iff_max_influence_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hT : ∀ n, T n ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hprim : ∀ n, (T n).IsPrimitive)
    (π : (n : ℕ) → Fin (n + 1) → ℝ)
    (hπ0 : ∀ n i, 0 ≤ π n i) (hπ1 : ∀ n, ∑ i, π n i = 1)
    (hstat : ∀ n, π n ᵥ* T n = π n)
    (x : (n : ℕ) → Fin (n + 1) → Ω → ℝ)
    (hxmeas : ∀ n i, Measurable (x n i))
    (hxindep : ∀ n, iIndepFun (x n) P)
    (hxbounds : ∀ n i, ∀ᵐ ω ∂P, x n i ω ∈ Set.Icc (0 : ℝ) 1)
    (μ c C : ℝ) (hxmean : ∀ n i, ∫ ω, x n i ω ∂P = μ)
    (hc : 0 < c) (hxvar : ∀ n i, c ≤ variance (x n i) P ∧ variance (x n i) P ≤ C) :
    TendstoInMeasure P (fun n ω => π n ⬝ᵥ (fun i => x n i ω)) atTop (fun _ => μ) ↔
      Tendsto (fun n => ⨆ i, π n i) atTop (nhds 0)

end WantedExt.Dynamics.GolubJacksonWisdomWanted
