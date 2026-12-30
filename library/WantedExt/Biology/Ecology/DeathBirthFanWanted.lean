/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DeathBirthFan
public import Domains.Biology.Ecology.DeathBirthFixationClasses
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order

/-!
# Limiting fixation on the Fan: reducer for two blades, transient amplifier for three or more

For death-Birth updating, the Fan $F_{n,m}$ (`fanWeights n m ε`) has one hub and $n \ge 2$ blades of
$m \ge 2$ vertices, with weight $1$ between two vertices of the same blade and weight $\epsilon > 0$
between the hub and each blade vertex. Allen et al. compute its effective population size
$N_{\mathrm{eff}}$ (`effectivePopSize`, of a solution of the coalescence-time equations
`IsCoalescenceTime`) and, for every mutant fitness $r > 0$ with $r \ne 1$, the limit of its fixation
probability as $\epsilon \to 0^+$ (`fanLimitFixation`). In the limit $\epsilon \to 0^+$ the Fan is a
reducer of fixation for $n = 2$ blades and a transient amplifier of selection for $n \ge 3$ (the
classes of `Domains.Biology.Ecology.DeathBirthFixationClasses`). `fanWeights_transientAmplifier`
states these results. At the neutral fitness $r = 1$ the fixation probability is $1/(n m + 1)$ for
every $\epsilon > 0$ (`DeathBirthWeakSelection.fixationProb_one`).

## References

* [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny, D. Parke,
  G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation for
  death-Birth updating on graphs* (Results, Examples, Fan; Fig 3)][allen2020transient]
-/

@[expose] public section

open Filter Topology

namespace Domains.Biology.Ecology.DeathBirthFan

open Domains.Biology.Ecology.DeathBirthMoran (fixationProb)
open Domains.Biology.Ecology.DeathBirthWeakSelection
  (IsCoalescenceTime effectivePopSize completeFixation)
open Domains.Biology.Ecology.DeathBirthFixationClasses (IsReducerOfFixation IsTransientAmplifier)

/-- **Limiting fixation on the Fan: reducer for two blades, transient amplifier for three or more.**
Let $F_{n,m}$ be the Fan with $n \ge 2$ blades of $m \ge 2$ vertices and hub weight $\epsilon > 0$
(`fanWeights n m ε`), a graph of size $N = n m + 1$, under death-Birth updating. For edge weights
$w_{ij}$, write $w_i = \sum_j w_{ij}$ for the weighted degree of the vertex $i$,
$p_{ij} = w_{ij} / w_i$ for the step probabilities of the random walk and $\pi_i = w_i / \sum_j w_j$
for its stationary distribution. Coalescence times $(\tau_{ij})$ solve $\tau_{ii} = 0$ and
$\tau_{ij} = 1 + \frac{1}{2} \sum_k (p_{ik} \tau_{jk} + p_{jk} \tau_{ik})$ for $i \ne j$
(`IsCoalescenceTime`); the remeeting time from $i$ is $\tau_i = 1 + \sum_j p_{ij} \tau_{ij}$, and
the effective population size is $N_{\mathrm{eff}} = \sum_i \pi_i \tau_i$ (`effectivePopSize`).
Write $\rho_\epsilon(r)$ for the fixation probability of a single mutant of fitness $r$ placed
uniformly at random (`DeathBirthMoran.fixationProb`), and let

$$E_{n,m}(\epsilon) = n m + 1 + \frac{\big(m - 1 - \epsilon (n m - 1)\big)\big(m (m - 1) (n - 2) +
\epsilon (n m^2 + n m - 4 m + 2) + 2 \epsilon^2 (n m - 1)\big)}{(m - 1 + 2 \epsilon)
\big(m (m - 1) + \epsilon (n m + 2 m - 1) + \epsilon^2 (n m + 1)\big)}$$

and

$$R_{n,m}(r) = \frac{n (m - 1) (1 - r^{-1}) (1 - r^{-(m+1)})}{(m n + 1) (1 - r^{-(m-1)})
(1 - r^{-n(m+1)})}$$

(`fanLimitFixation n m r`). Then:

1. For every $\epsilon > 0$ the coalescence-time equations have a solution, and
   $N_{\mathrm{eff}} = E_{n,m}(\epsilon)$.
2. For $0 < \epsilon < (m - 1) / (n m - 1)$, $N_{\mathrm{eff}} > N$: the Fan is an amplifier of
   weak selection.
3. As $\epsilon \to 0^+$, $N_{\mathrm{eff}} \to n m + n - 1$.
4. For every $r > 0$ with $r \ne 1$, $\rho_\epsilon(r) \to R_{n,m}(r)$ as $\epsilon \to 0^+$.
5. The limit $R_{n,m}$ is a reducer of fixation (`IsReducerOfFixation`) for $n = 2$ and a
   transient amplifier of selection (`IsTransientAmplifier`) for every $n \ge 3$.
6. The largest ratio $N_{\mathrm{eff}} / N$ is approached for $m = 2$, $\epsilon \to 0$ and then
   $n \to \infty$: $N_{\mathrm{eff}} / N < 3/2$ for all $n, m \ge 2$ and $\epsilon > 0$, and for
   $m = 2$ the limits as $\epsilon \to 0^+$ of $N_{\mathrm{eff}} / N$ tend to $3/2$ as
   $n \to \infty$.
7. In that limit the Fan amplifies exactly for $1 < r < (1 + \sqrt 5)/2$: for $r > 0$ with
   $r \ne 1$, the limit of $R_{n,2}(r)$ as $n \to \infty$ exceeds the limit as $n \to \infty$ of
   the complete-graph closed form $((N - 1) / N) (1 - r^{-1}) / (1 - r^{-(N-1)})$ with
   $N = 2n + 1$ (`completeFixation`) exactly when $1 < r < (1 + \sqrt 5)/2$.

Source: [B. Allen, C. Sample, R. Jencks, J. Withers, P. Steinhagen, L. Brizuela, J. Kolodny,
D. Parke, G. Lippner, Y. A. Dementieva, *Transient amplifiers of selection and reducers of fixation
for death-Birth updating on graphs* (Methods, Model: the fixation probability, the Definition and
Eq (1); Methods, Coalescing random walks: the coalescence times and Eqs (5)–(6); Results, Fixation
probability under weak selection: Eq (9) and the Definition after it; Results, Examples, Fan:
Eqs (14) and (15) and the paragraphs around them; Fig 3B and 3D; Discussion, Transient amplifiers
of selection, with Fig 3D)][allen2020transient]; that discussion names the 2-Fan $F_{n,2}$ with
$n \to \infty$ as the strongest of the transient amplifiers the authors found. -/
theorem_wanted fanWeights_transientAmplifier :
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
      (∀ ε : ℝ, 0 < ε → ∃ τ : Fin (n * m + 1) → Fin (n * m + 1) → ℝ,
        IsCoalescenceTime (fanWeights n m ε) τ ∧
        effectivePopSize (fanWeights n m ε) τ = (n * m + 1 : ℝ) +
          (m - 1 - ε * (n * m - 1)) *
              (m * (m - 1) * (n - 2) + ε * (n * m ^ 2 + n * m - 4 * m + 2) +
                2 * ε ^ 2 * (n * m - 1)) /
            ((m - 1 + 2 * ε) *
              (m * (m - 1) + ε * (n * m + 2 * m - 1) + ε ^ 2 * (n * m + 1)))) ∧
      (∀ ε : ℝ, 0 < ε → ε < ((m : ℝ) - 1) / (n * m - 1) →
        ∀ τ, IsCoalescenceTime (fanWeights n m ε) τ →
          (n * m + 1 : ℝ) < effectivePopSize (fanWeights n m ε) τ) ∧
      (∀ τ : ℝ → Fin (n * m + 1) → Fin (n * m + 1) → ℝ,
        (∀ ε, 0 < ε → IsCoalescenceTime (fanWeights n m ε) (τ ε)) →
        Tendsto (fun ε => effectivePopSize (fanWeights n m ε) (τ ε)) (𝓝[>] 0)
          (𝓝 ((n : ℝ) * m + n - 1))) ∧
      (∀ r : ℝ, 0 < r → r ≠ 1 →
        Tendsto (fun ε => fixationProb (fanWeights n m ε) r) (𝓝[>] 0)
          (𝓝 (fanLimitFixation n m r))) ∧
      (n = 2 → IsReducerOfFixation (fanLimitFixation n m) (n * m + 1)) ∧
      (3 ≤ n → IsTransientAmplifier (fanLimitFixation n m) (n * m + 1))) ∧
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → ∀ ε : ℝ, 0 < ε →
      ∀ τ, IsCoalescenceTime (fanWeights n m ε) τ →
        effectivePopSize (fanWeights n m ε) τ / (n * m + 1) < 3 / 2) ∧
    (∃ L : ℕ → ℝ,
      (∀ n : ℕ, 2 ≤ n → ∀ τ : ℝ → Fin (n * 2 + 1) → Fin (n * 2 + 1) → ℝ,
        (∀ ε, 0 < ε → IsCoalescenceTime (fanWeights n 2 ε) (τ ε)) →
        Tendsto (fun ε => effectivePopSize (fanWeights n 2 ε) (τ ε) / (n * 2 + 1)) (𝓝[>] 0)
          (𝓝 (L n))) ∧
      Tendsto L atTop (𝓝 (3 / 2))) ∧
    ∀ r : ℝ, 0 < r → r ≠ 1 → ∃ a b : ℝ,
      Tendsto (fun n : ℕ => fanLimitFixation n 2 r) atTop (𝓝 a) ∧
      Tendsto (fun n : ℕ => completeFixation (n * 2 + 1) r) atTop (𝓝 b) ∧
      (b < a ↔ 1 < r ∧ r < (1 + Real.sqrt 5) / 2)

end Domains.Biology.Ecology.DeathBirthFan
