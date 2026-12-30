/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

/-!
# Global stability and persistence threshold under impulsive breeding-site removal

The repository page states two results for the two-stage mosquito model of
`Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval`:

* for a constant carrying capacity, the trivial equilibrium is globally asymptotically stable on
  the invariant box when the basic offspring number is at most $1$, and the positive equilibrium
  is globally asymptotically stable there when it exceeds $1$
  (`globally_stable_of_constant_capacity`);
* under periodic removal of breeding sites, an offspring number above an explicit threshold gives a
  unique positive periodic solution that attracts every nontrivial solution
  (`persistence_threshold`).

The positive invariance of the box, the periodic carrying capacity and its attraction, the
instability of the trivial equilibrium for an offspring number above $1$ and the monotonicity of
the threshold are proved in `Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval`.
-/

public section

open Filter Topology Set

namespace WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted

open Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

/-- **Global stability for a constant carrying capacity.** Let $r, b, \nu_L, \mu_L, \mu_v > 0$ be
the sex ratio, the daily egg output, the maturation rate and the mortalities of the aquatic stages
and of adult females, with basic offspring number $\mathcal N = \nu_L r b/((\nu_L + \mu_L)\mu_v)$,
and let $K > 0$ be a constant carrying capacity. Consider the solutions $(L, A)$ on $[0, \infty)$
of

$$L' = rbA\Big(1 - \frac{L}{K}\Big) - (\nu_L + \mu_L)L, \qquad A' = \nu_L L - \mu_v A$$

(continuous functions whose right derivatives are given by these equations) that start in the box
$\mathcal K = \{(L, A) : 0 \le L \le K,\ 0 \le A \le \nu_L K/\mu_v\}$. The repository page
states the following.

- If $\mathcal N \le 1$, the trivial equilibrium $(0, 0)$ is globally asymptotically stable for
  these solutions: for every $\varepsilon > 0$ there is $\delta > 0$ such that every such solution
  with $|L(0)|, |A(0)| < \delta$ satisfies $|L(t)|, |A(t)| < \varepsilon$ for all $t \ge 0$, and
  every such solution tends to $(0, 0)$.
- If $\mathcal N > 1$, the positive equilibrium $(L^*, A^*)$ with $L^* = K(1 - 1/\mathcal N)$ and
  $A^* = \nu_L L^*/\mu_v$ is globally asymptotically stable for these solutions, except the
  trivial one: it is stable in the same sense, and every such solution other than the solution
  starting at $(0, 0)$, which stays there, tends to $(L^*, A^*)$.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem_wanted globally_stable_of_constant_capacity (p : Params) (K : ℝ) :
    (offspringNumber p ≤ 1 →
      (∀ ε > 0, ∃ δ > 0, ∀ L A : ℝ → ℝ, IsSolution p (fun _ ↦ K) L A →
        0 ≤ L 0 → L 0 ≤ K → 0 ≤ A 0 → A 0 ≤ p.νL / p.μv * K → |L 0| < δ → |A 0| < δ →
        ∀ t, 0 ≤ t → |L t| < ε ∧ |A t| < ε) ∧
      ∀ L A : ℝ → ℝ, IsSolution p (fun _ ↦ K) L A →
        0 ≤ L 0 → L 0 ≤ K → 0 ≤ A 0 → A 0 ≤ p.νL / p.μv * K →
        Tendsto L atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 0)) ∧
    (1 < offspringNumber p →
      (∀ ε > 0, ∃ δ > 0, ∀ L A : ℝ → ℝ, IsSolution p (fun _ ↦ K) L A →
        0 ≤ L 0 → L 0 ≤ K → 0 ≤ A 0 → A 0 ≤ p.νL / p.μv * K →
        |L 0 - K * (1 - 1 / offspringNumber p)| < δ →
        |A 0 - p.νL / p.μv * (K * (1 - 1 / offspringNumber p))| < δ →
        ∀ t, 0 ≤ t → |L t - K * (1 - 1 / offspringNumber p)| < ε ∧
          |A t - p.νL / p.μv * (K * (1 - 1 / offspringNumber p))| < ε) ∧
      ∀ L A : ℝ → ℝ, IsSolution p (fun _ ↦ K) L A →
        0 ≤ L 0 → L 0 ≤ K → 0 ≤ A 0 → A 0 ≤ p.νL / p.μv * K → (L 0 ≠ 0 ∨ A 0 ≠ 0) →
        Tendsto L atTop (𝓝 (K * (1 - 1 / offspringNumber p))) ∧
          Tendsto A atTop (𝓝 (p.νL / p.μv * (K * (1 - 1 / offspringNumber p)))))

/-- **Persistence threshold under periodic removal of breeding sites.** Let
$r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex ratio, the daily egg output, the maturation rate and the
mortalities of the aquatic stages and of adult females, with basic offspring number
$\mathcal N = \nu_L r b/((\nu_L + \mu_L)\mu_v)$, and let $r_K, K_{\max}, \tau > 0$ be the
regrowth rate of breeding sites, the maximal carrying capacity and the period of the removal
campaigns. The fraction $\gamma(H) \in (0, 1)$ removed at a campaign depends on the level $H$ of
household protective behavior, and the campaign at time $m\tau$ removes the fraction
$\gamma(H(m\tau))$, where $H(t) \to H_0$ as $t \to \infty$. Put
$C = r_K\gamma(H_0)/(1 - e^{-r_K\tau})$ and let $K_{per}$ be the periodic carrying capacity for
the fraction $\gamma(H_0)$,

$$K_{per}(t) = \Big(1 - \frac{\gamma(H_0) e^{-r_K(t - n\tau)}}
{1 - (1 - \gamma(H_0))e^{-r_K\tau}}\Big)K_{\max}, \qquad t \in [n\tau, (n + 1)\tau).$$

The repository page states that if

$$\mathcal N > \Big(1 + \frac{\mu_v}{\nu_L}\frac{C}{1 - \gamma(H_0)}\Big)
\Big(1 + \frac{1}{\nu_L + \mu_L}\frac{C}{1 - \gamma(H_0)}\Big),$$

then the mosquito model

$$L' = rbA\Big(1 - \frac{L}{K}\Big) - (\nu_L + \mu_L)L, \qquad A' = \nu_L L - \mu_v A$$

driven by $K = K_{per}$ has a unique positive $\tau$-periodic solution $(L_{per}, A_{per})$, and
that it attracts every solution of the coupled system that starts in the set
$\{0 \le L \le K_{\max},\ 0 \le A \le \nu_L K_{\max}/\mu_v\}$ other than the trivial one: if the
carrying capacity $K$ solves the impulsive equation

$$K' = r_K(K_{\max} - K), \qquad K\big((m\tau)^+\big) = (1 - \gamma(H(m\tau)))K(m\tau)$$

with $0 < K(0) \le K_{\max}$ and $(L, A)$ solves the mosquito model driven by $K$ with
$(L(0), A(0)) \ne (0, 0)$ in that set, then $K(t) - K_{per}(t) \to 0$, $L(t) - L_{per}(t) \to 0$
and $A(t) - A_{per}(t) \to 0$ as $t \to \infty$. Solutions are taken on $[0, \infty)$, continuous
with right derivatives given by the equations for the mosquito model, and continuous from the right
with a limit from the left at each campaign for the carrying capacity. The hypothesis that
$\gamma$ is continuous at $H_0$ is ours.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem_wanted persistence_threshold (p : Params) (c : Control) (γ : ℝ → Ioo (0 : ℝ) 1)
    (H : ℝ → ℝ) (H₀ : ℝ) (hH : Tendsto H atTop (𝓝 H₀))
    (hγ : ContinuousAt (fun h ↦ (γ h : ℝ)) H₀)
    (hN : (1 + p.μv / p.νL * (c.rK * γ H₀ / (1 - Real.exp (-c.rK * c.τ)) / (1 - γ H₀))) *
        (1 + 1 / (p.νL + p.μL) * (c.rK * γ H₀ / (1 - Real.exp (-c.rK * c.τ)) / (1 - γ H₀))) <
      offspringNumber p) :
    ∃ Lper Aper : ℝ → ℝ, Function.Periodic Lper c.τ ∧ Function.Periodic Aper c.τ ∧
      (∀ t, 0 < Lper t ∧ 0 < Aper t) ∧ IsSolution p (periodicCapacity c (γ H₀)) Lper Aper ∧
      (∀ L' A' : ℝ → ℝ, Function.Periodic L' c.τ → Function.Periodic A' c.τ →
        (∀ t, 0 < L' t ∧ 0 < A' t) → IsSolution p (periodicCapacity c (γ H₀)) L' A' →
        L' = Lper ∧ A' = Aper) ∧
      ∀ K L A : ℝ → ℝ, IsCapacitySolution c (fun m : ℕ ↦ γ (H (m * c.τ))) K →
        0 < K 0 → K 0 ≤ c.Kmax → IsSolution p K L A →
        0 ≤ L 0 → L 0 ≤ c.Kmax → 0 ≤ A 0 → A 0 ≤ p.νL / p.μv * c.Kmax → (L 0 ≠ 0 ∨ A 0 ≠ 0) →
        Tendsto (fun t ↦ K t - periodicCapacity c (γ H₀) t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ L t - Lper t) atTop (𝓝 0) ∧ Tendsto (fun t ↦ A t - Aper t) atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted
