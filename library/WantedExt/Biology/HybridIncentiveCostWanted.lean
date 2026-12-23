/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.HybridIncentiveCost

/-!
# Hybrid reward–punishment incentives and the cooperation threshold

For the Fermi chain of a cooperation dilemma with an institutional incentive, the ratio of the
fixation probabilities of a single cooperator and a single defector is an explicit exponential,
which gives the incentive threshold for a desired long-run frequency of cooperation; and, for a
nonnegative incentive, the hybrid incentive, which rewards cooperators or punishes defectors,
whichever is cheaper, costs no more than either incentive alone. This module states that target,
for the definitions of `Domains.Biology.Dynamics.HybridIncentiveCost`,
`Domains.Biology.Dynamics.InstitutionalIncentiveCost` and
`Domains.Biology.Ecology.PairwiseComparisonRanking`.

## Main results

* `WantedExt.Biology.HybridIncentiveCostWanted.hybridCost_le_and_cooperationThreshold`: the
  target statement.

The module `Domains.Biology.Dynamics.HybridIncentiveCost` proves the first, second, fourth and
fifth items of the target statement as `fixation_div_fixation`, `le_cooperationFrequency_iff`,
`hybridCost_eq_reward` and `hybridCost_eq_punishment`. It also proves, as `hybridCost_zero`, that
the three costs vanish without incentive.

## References

* [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional incentives
  for promoting cooperation in finite populations* (Journal of Mathematical Biology 87 (2023),
  article 77, Section 2, Equations (1)–(7) and Proposition 1)][duong2023hybrid]
-/

@[expose] public section

namespace WantedExt.Biology.HybridIncentiveCostWanted

open Domains.Biology.Dynamics.InstitutionalIncentiveCost
open Domains.Biology.Ecology.PairwiseComparisonRanking (fixation)

/-- **Hybrid reward–punishment incentives and the cooperation threshold.** Consider a population
of $N \ge 2$ players with payoff difference $\delta$ between cooperators and defectors (for
instance the donation game's `donationPayoffDifference` or the public goods game's
`publicGoodsPayoffDifference`), strategy updates by the Fermi rule with selection intensity
$\beta > 0$, an incentive $\theta$ and efficiency ratios $a, b > 0$. Let $\rho_{D,C}$ and
$\rho_{C,D}$ be the fixation probabilities of a single cooperator and of a single defector, the
fixation probabilities `fixation` of the pairwise comparison process with the Fermi function
`Real.sigmoid` and the constant payoff advantage $\delta + \theta$, respectively
$-(\delta + \theta)$. Let $E_{\mathrm{mix}}(\theta)$ be the expected total cost `hybridCost` of
the hybrid incentive, and let $E_r(\theta)$ and $E_p(\theta)$ be the expected total costs of
reward alone at $\theta/a$ per cooperator and of punishment alone at $\theta/b$ per defector,
`expectedCost true N β δ θ` divided by $a$ and `expectedCost false N β δ θ` divided by $b$.

**Cooperation threshold.**

1. For every $\theta$, $\rho_{D,C} / \rho_{C,D} = e^{\beta(N-1)(\delta + \theta)}$.
2. For every $\theta$ and every $\omega \in (0, 1)$, the long-run frequency of cooperation
   $\rho_{D,C} / (\rho_{D,C} + \rho_{C,D})$ (`cooperationFrequency`) is at least $\omega$ if and
   only if $\theta \ge \theta_0(\omega) = \frac{1}{(N-1)\beta}\log\frac{\omega}{1-\omega} - \delta$
   (`cooperationThreshold`).

**Hybrid incentives are cheaper for nonnegative incentives.**

3. For every incentive $\theta \ge 0$, for which, with $j$ cooperators, the payment
   $\theta \min(j/a, (N-j)/b)$ is the cheaper of $\theta j/a$ and $\theta (N-j)/b$ (see
   `hybridCost`), $E_{\mathrm{mix}}(\theta) \le \min\{E_r(\theta), E_p(\theta)\}$.
4. If $b/a \le 1/(N-1)$, then $E_{\mathrm{mix}}(\theta) = E_r(\theta)$ for every $\theta$.
5. If $b/a \ge N - 1$, then $E_{\mathrm{mix}}(\theta) = E_p(\theta)$ for every $\theta$.
6. If $1/(N-1) < b/a < N - 1$, then
   $E_{\mathrm{mix}}(\theta) < \min\{E_r(\theta), E_p(\theta)\}$ for every $\theta > 0$.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2.2.2, Equations (5) and (6), and Proposition 1)][duong2023hybrid].

Source claims: The hybrid incentive requires the institution to observe the number of
cooperators (Proposition 1). -/
public theorem_wanted hybridCost_le_and_cooperationThreshold {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : 0 < β) (δ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ θ : ℝ, fixation Real.sigmoid β N (fun _ => δ + θ) /
        fixation Real.sigmoid β N (fun _ => -(δ + θ)) =
      Real.exp (β * ((N : ℝ) - 1) * (δ + θ))) ∧
    (∀ θ ω : ℝ, 0 < ω → ω < 1 →
      (ω ≤ cooperationFrequency N β δ θ ↔ cooperationThreshold N β δ ω ≤ θ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → hybridCost N β δ θ a b ≤
      min (expectedCost true N β δ θ / a) (expectedCost false N β δ θ / b)) ∧
    (b / a ≤ 1 / ((N : ℝ) - 1) →
      ∀ θ : ℝ, hybridCost N β δ θ a b = expectedCost true N β δ θ / a) ∧
    ((N : ℝ) - 1 ≤ b / a →
      ∀ θ : ℝ, hybridCost N β δ θ a b = expectedCost false N β δ θ / b) ∧
    (1 / ((N : ℝ) - 1) < b / a → b / a < (N : ℝ) - 1 → ∀ θ : ℝ, 0 < θ →
      hybridCost N β δ θ a b <
        min (expectedCost true N β δ θ / a) (expectedCost false N β δ θ / b))

end WantedExt.Biology.HybridIncentiveCostWanted
