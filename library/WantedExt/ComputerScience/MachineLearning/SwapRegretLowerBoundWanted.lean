/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.TreeSwap

/-!
# Lower bounds for distributional swap regret

An oblivious adversary draws a whole reward table before play. The learner sees only the
loss vectors of earlier rounds and its own independent random seed.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open Filter MeasureTheory Topology

/-- **Exponential dependence on inverse swap regret.** In each bound there is one probability
law on tables of $T$ reward vectors $u_t \in [0,1]^N$ that works for every learner. On round
$t$ the learner chooses a distribution $p_t$ on the $N$ actions measurably from a seed of
arbitrary law, independent of the table, and the preceding loss vectors $\ell_s=1-u_s$.
The cumulative swap regret
$$
R=\max_{\phi:[N]\to[N]}\sum_{t,a}p_t(a)(\ell_t(a)-\ell_t(\phi(a)))
$$
is integrable, and expectation averages over both draws after maximization. Logs are natural.

1. There are absolute constants $c,c'>0$ such that for every positive integer $N$,
   $0<\varepsilon<1$ and positive integer $T$ with
   $T\le c\min\{\exp(c'\varepsilon^{-1/6}),N/((\log N)^{12}\varepsilon^2)\}$,
   the law can ensure $\mathbb E[R]/T\ge\varepsilon$ with $\sum_a u_t(a)\le 1$ almost
   surely in every round. At $N=1$ division by zero is taken as zero, so no positive
   horizon meets the condition.
2. There are an absolute constant $C>0$ and a real sequence $\delta_N\to 0$ as $N\to\infty$
   such that for all sufficiently large integers $N,T$ (independent thresholds at least two),
   a law without the sum constraint ensures
   $\mathbb E[R]\ge C\min\{T/\log T,\sqrt{N^{1-\delta_N}T}\}$.

Source: [Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From External to Swap Regret
2.0: An Efficient Reduction for Large Action Spaces* (STOC 2024, arXiv:2310.19786, Corollary 4.2
and Theorem 1.7)][dagan2023swap] (not read; unverified).

Source: B. Peng and A. Rubinstein, *Fast Swap Regret Minimization and Applications to Approximate
Correlated Equilibria*, STOC 2024, arXiv:2310.19647, Theorem 1.2 (not read; unverified). -/
theorem_wanted swapRegret_oblivious_lower_bounds :
    let forces (N T : ℕ) [NeZero N] (F : Set (Fin N → ℝ)) (b : ℝ) : Prop :=
      ∃ ν : Measure (Fin T → Fin N → ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ u ∂ν, ∀ t, u t ∈ F) ∧
        ∀ (Ξ : Type*) [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
          (A : Ξ → List (Fin N → ℝ) → Convexity.StdSimplex ℝ (Fin N)),
          IsMeasurableRegretLearner A →
          let R := fun x : Ξ × (Fin T → Fin N → ℝ) =>
            let loss := fun t a => 1 - x.2 t a
            swapRegret (fun t : Fin T => (A x.1 ((List.ofFn loss).take t)).weights) loss
          Integrable R (μ.prod ν) ∧ b ≤ ∫ x, R x ∂(μ.prod ν)
    (∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧
      ∀ (N : ℕ) [NeZero N] (ε : ℝ), ε ∈ Set.Ioo 0 1 → ∀ T : ℕ, 0 < T →
        (T : ℝ) ≤ c * min (Real.exp (c' * ε ^ (-1 / 6 : ℝ)))
          ((N : ℝ) / (Real.log N ^ 12 * ε ^ 2)) →
        forces N T {u | (∀ a, u a ∈ Set.Icc 0 1) ∧ ∑ a, u a ≤ 1} (ε * T)) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∃ N₀ T₀ : ℕ, 2 ≤ N₀ ∧ 2 ≤ T₀ ∧
        ∀ (N : ℕ) [NeZero N] (T : ℕ), N₀ ≤ N → T₀ ≤ T →
          forces N T {u | ∀ a, u a ∈ Set.Icc 0 1}
            (C * min ((T : ℝ) / Real.log T) (Real.sqrt ((N : ℝ) ^ (1 - δ N) * T)))

end MathlibExt.GameTheory.Regret
