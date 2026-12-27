/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MultilevelReplicator
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Long-time behavior of multilevel replicator dynamics for two-strategy social dilemmas

Target statements about the measure-valued solutions of the two-level replicator equation for
groups playing a symmetric two-strategy game with payoffs `R`, `S`, `T`, `P`, with
`α = R - S - T + P`, `β = S - P`, `γ = S + T - 2 P` and relative strength `λ` of between-group
selection. Hölder exponents are defined with limits.

* in the Prisoner's Dilemma and the Hawk–Dove game, the Hölder exponent near full cooperation is
  the same at every time `t ≥ 0` as at time `0`, and a regular tail near full cooperation stays
  regular with the same exponent (regularity fixes the exponent; it does not ask for a power law
  `μ([1 - y, 1]) ∼ C y ^ θ` with `0 < C < ∞`);
* in the Hawk–Dove game with `λ ≥ 0`, an initial law whose Hölder exponent `ζ` near `0` is
  positive and whose tail near `1` is regular with its Hölder exponent `θ` near `1`, where
  `λ (γ - (β + |α|)) < |α| θ`, leads to weak convergence to the Dirac mass at `β / |α|`;
* in the Hawk–Dove game with `θ > 0` and `λ (γ - (β + |α|)) > |α| θ`, an explicit density
  defines a steady state whose tail near `1` is regular with Hölder exponent `θ`, and
  for `θ ≥ 1` its modal composition tends, as `λ → ∞`, to `γ / |α| - 1` if `γ < 2 |α|`, which
  is smaller than the maximizer `γ / (2 |α|)` of the average group payoff on `[0, 1]`, and to
  `1` if `γ > 2 |α|`;
* in the Stag Hunt with `λ > 0`, an initial law with a density and mass in every `[z, 1]`,
  `z < 1`, leads to weak convergence to the Dirac mass at `1`;
* in the anti-coordination games `T > S > R > P` and `S > T > R > P` with `λ ≥ 0`, an initial law
  with positive Hölder exponents near `0` and near `1` leads to weak convergence to the Dirac
  mass at `β / |α|`.

## References

* [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
  Dilemmas* (§§2.1, 3.3, 5 and 6)][cooney2019multilevel] (not read; unverified)
-/

public section

namespace Domains.Biology.Dynamics.MultilevelReplicator

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- **Conservation of the Hölder exponent near full cooperation.** Let $R$, $S$, $T$, $P$ be the
payoffs of a Prisoner's Dilemma ($T > R > P > S$) or of a Hawk–Dove game ($T > R > S > P$), let
$\lambda$ be real, and let $(\mu_t)_{t \in \mathbb{R}}$ be a family of probability measures on
$\mathbb{R}$ that solves the two-level replicator equation
$\partial_t f = -\partial_x[x(1-x)(\pi_C(x) - \pi_D(x)) f] + \lambda f [G(x) - \int G f]$ in the
measure-valued sense with initial law $\mu_0$: for $t \ge 0$ each $\mu_t$ is carried by
$[0, 1]$, the family starts at $\mu_0$, and for every continuously differentiable
$\psi : \mathbb{R} \to \mathbb{R}$ the map $t \mapsto \int \psi \, d\mu_t$ has, within
$[0, \infty)$, the derivative
$\int \big(x(1-x)(\pi_C(x) - \pi_D(x))\psi'(x) + \lambda (G(x) - \int G \, d\mu_t)\psi(x)\big)
\, d\mu_t(x)$, where $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$. Then for every $t \ge 0$ the Hölder exponent of
$\mu_t$ near $x = 1$ equals that of $\mu_0$, and for every $\vartheta \in [0, \infty]$, if the
tail of $\mu_0$ near $x = 1$ is regular with exponent $\vartheta$, so is the tail of $\mu_t$.
Here the Hölder exponent of a measure $\mu$ near $x = 1$ is the infimum, in $[0, \infty]$, of the
real $\Theta \ge 0$ for which $\mu([1 - y, 1]) / y^\Theta$ (taken in $[0, \infty]$) has a
positive limit in $[0, \infty]$ as $y \to 0^+$ (the infimum of the empty set being $\infty$),
and the tail of $\mu$ near $x = 1$ is regular with exponent $\vartheta$ when that quotient tends
to $0$ for every real $0 \le \Theta < \vartheta$ and to $\infty$ for every real
$\Theta > \vartheta$. Regularity fixes the exponent but asks nothing at $\Theta = \vartheta$: it
does not ask for a finite positive limit of the quotient there, that is, for a power law
$\mu([1 - y, 1]) \sim C y^\vartheta$ with $0 < C < \infty$, and the statement does not assert
that such a power law of $\mu_0$ carries over to $\mu_t$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§3.3, Propositions 3.1 and 3.2 with Definition 3.1 and the rankings of eqs. (2.2a) and
(2.2b), whose proofs show that the regular tail is conserved, pp. 18–21)][cooney2019multilevel]
(not read; unverified). -/
theorem_wanted limitHolderExponentNearOne_conserved {R S T P lam : ℝ}
    (hgame : (T > R ∧ R > P ∧ P > S) ∨ (T > R ∧ R > S ∧ S > P))
    {μ₀ : ProbabilityMeasure ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : IsTwoLevelSolution R S T P lam μ₀ μ) {t : ℝ} (ht : 0 ≤ t) :
    limitHolderExponentNearOne (μ t : Measure ℝ) = limitHolderExponentNearOne (μ₀ : Measure ℝ) ∧
      ∀ ϑ : ℝ≥0∞, HasRegularTailNearOne (μ₀ : Measure ℝ) ϑ →
        HasRegularTailNearOne (μ t : Measure ℝ) ϑ

/-- **Hawk–Dove game below the threshold: concentration at the within-group equilibrium.** Let
$R$, $S$, $T$, $P$ be the payoffs of a Hawk–Dove game ($T > R > S > P$, which gives
$\alpha < 0 < \beta < |\alpha|$), with $\alpha = R - S - T + P$, $\beta = S - P$ and
$\gamma = S + T - 2P$. Let $\lambda \ge 0$ and let $(\mu_t)_{t \in \mathbb{R}}$ be a family of
probability measures on $\mathbb{R}$ that solves the two-level replicator equation
$\partial_t f = -\partial_x[x(1-x)(\pi_C(x) - \pi_D(x)) f] + \lambda f [G(x) - \int G f]$ in the
measure-valued sense with initial law $\mu_0$ (for $t \ge 0$ each $\mu_t$ is carried by
$[0, 1]$, the family starts at $\mu_0$, and for every continuously differentiable $\psi$ the map
$t \mapsto \int \psi \, d\mu_t$ has, within $[0, \infty)$, the derivative
$\int \big(x(1-x)(\pi_C(x) - \pi_D(x))\psi'(x) + \lambda (G(x) - \int G \, d\mu_t)\psi(x)\big)
\, d\mu_t(x)$, where $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$). Suppose that the Hölder exponent $\zeta$ of $\mu_0$
near $x = 0$ is positive, that the tail of $\mu_0$ near $x = 1$ is regular with exponent equal to
the Hölder exponent $\theta$ of $\mu_0$ near $x = 1$, and that
$\lambda(\gamma - (\beta + |\alpha|)) < |\alpha|\theta$, with both sides read in $[0, \infty]$
and the left side replaced by $0$ if it is negative. Then $\mu_t$ converges weakly to the Dirac
mass at $\beta / |\alpha|$ as $t \to \infty$: $\int g \, d\mu_t \to g(\beta / |\alpha|)$ for
every bounded continuous $g : \mathbb{R} \to \mathbb{R}$. Here the Hölder exponents of a measure
$\mu$ near $x = 0$ and near $x = 1$ are the infima, in $[0, \infty]$, of the real $\Theta \ge 0$
for which $\mu([0, y]) / y^\Theta$, respectively $\mu([1 - y, 1]) / y^\Theta$ (taken in
$[0, \infty]$), has a positive limit in $[0, \infty]$ as $y \to 0^+$ (the infimum of the empty
set being $\infty$), and the tail of $\mu$ near $x = 1$ is regular with exponent
$\vartheta \in [0, \infty]$ when $\mu([1 - y, 1]) / y^\Theta$ tends to $0$ for every real
$0 \le \Theta < \vartheta$ and to $\infty$ for every real $\Theta > \vartheta$ (regularity asks
nothing at $\Theta = \vartheta$, so it does not ask for a power law
$\mu([1 - y, 1]) \sim C y^\vartheta$ with $0 < C < \infty$).

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§5.1, Proposition 5.1 with Definition 3.1, eq. (5.4) and the ranking of eq. (2.2b), under
the standing assumption $\zeta > 0$ of §5.1)][cooney2019multilevel] (not read; unverified), whose
statement leaves implicit, and whose proof uses, the assumption $\lambda \ge 0$ (proof of Lemma 5.1,
p. 34) and a bound of the tail of $\mu_0$ near $x = 1$ by powers of $y$ (eq. (5.10)). -/
theorem_wanted hawkDove_tendsto_diracProba_equilibrium {R S T P lam : ℝ}
    (hHD : T > R ∧ R > S ∧ S > P) (hlam : 0 ≤ lam)
    {μ₀ : ProbabilityMeasure ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : IsTwoLevelSolution R S T P lam μ₀ μ)
    (hζ : 0 < limitHolderExponentNearZero (μ₀ : Measure ℝ))
    (hreg : HasRegularTailNearOne (μ₀ : Measure ℝ) (limitHolderExponentNearOne (μ₀ : Measure ℝ)))
    (hθ : ENNReal.ofReal (lam * ((S + T - 2 * P) - ((S - P) + |R - S - T + P|))) <
      ENNReal.ofReal |R - S - T + P| * limitHolderExponentNearOne (μ₀ : Measure ℝ)) :
    Tendsto μ atTop (𝓝 (diracProba ((S - P) / |R - S - T + P|)))

/-- **Hawk–Dove game above the threshold: steady densities.** Let $R$, $S$, $T$, $P$ be the
payoffs of a Hawk–Dove game ($T > R > S > P$, which gives $\alpha < 0 < \beta < |\alpha|$), with
$\alpha = R - S - T + P$, $\beta = S - P$ and $\gamma = S + T - 2P$. Let $\theta > 0$ (for
$\theta \le 0$ the factor $(1 - x)^{\theta - 1}$ below is not integrable near $x = 1$) and
$\lambda$ satisfy
$\lambda(\gamma - (\beta + |\alpha|)) > |\alpha|\theta$. Then the unnormalized steady density
$p^\lambda_\theta(x) = x^{(\lambda(|\alpha| - \gamma) + (|\alpha| - \beta)\theta)/\beta - 1}
(1 - x)^{\theta - 1}
(|\alpha| x - \beta)^{(\lambda(\gamma - |\alpha| - \beta) - |\alpha|\theta)/\beta - 1}$ on
$\beta / |\alpha| < x \le 1$, extended by $0$, has a Lebesgue integral $Z$ for which the measure
$\nu$ with density $p^\lambda_\theta / Z$ is a probability law, and $\nu$ is a steady state: the
constant family $\mu_t = \nu$ solves the two-level replicator equation
$\partial_t f = -\partial_x[x(1-x)(\pi_C(x) - \pi_D(x)) f] + \lambda f [G(x) - \int G f]$ in the
measure-valued sense with initial law $\nu$ (for $t \ge 0$ each $\mu_t$ is carried by
$[0, 1]$, the family starts at $\nu$, and for every continuously differentiable $\psi$ the map
$t \mapsto \int \psi \, d\mu_t$ has, within $[0, \infty)$, the derivative
$\int \big(x(1-x)(\pi_C(x) - \pi_D(x))\psi'(x) + \lambda (G(x) - \int G \, d\mu_t)\psi(x)\big)
\, d\mu_t(x)$, where $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$). Moreover the Hölder exponent of $\nu$ near $x = 1$ is
$\theta$, and the tail of $\nu$ near $x = 1$ is regular with exponent $\theta$. Here the Hölder
exponent of a measure $\mu$ near $x = 1$ is the infimum, in $[0, \infty]$, of the real
$\Theta \ge 0$ for which $\mu([1 - y, 1]) / y^\Theta$ (taken in $[0, \infty]$) has a positive
limit in $[0, \infty]$ as $y \to 0^+$, and the tail is regular with exponent $\theta$ when that
quotient tends to $0$ for every real $0 \le \Theta < \theta$ and to $\infty$ for every real
$\Theta > \theta$ (regularity asks nothing at $\Theta = \theta$, so it does not ask for a power
law $\nu([1 - y, 1]) \sim C y^\theta$ with $0 < C < \infty$).

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§5.2, eqs. (5.13)–(5.17) and the ranking of eq. (2.2b), where the Hölder exponent of a
steady density near $x = 1$ is computed with the limit of Definition 3.1 as in
§4.2)][cooney2019multilevel] (not read; unverified). -/
theorem_wanted hawkDove_steadyState {R S T P lam θ : ℝ} (hHD : T > R ∧ R > S ∧ S > P)
    (hθ : 0 < θ)
    (hlam : |R - S - T + P| * θ < lam * ((S + T - 2 * P) - ((S - P) + |R - S - T + P|))) :
    ∃ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) = hawkDoveSteadyState R S T P lam θ ∧
      IsTwoLevelSolution R S T P lam ν (fun _ => ν) ∧
      limitHolderExponentNearOne (ν : Measure ℝ) = ENNReal.ofReal θ ∧
      HasRegularTailNearOne (ν : Measure ℝ) (ENNReal.ofReal θ)

/-- **Hawk–Dove game: modal composition at strong between-group selection.** Let $R$, $S$, $T$,
$P$ be the payoffs of a Hawk–Dove game ($T > R > S > P$, which gives
$\alpha < 0 < \beta < |\alpha|$), with $\alpha = R - S - T + P$, $\beta = S - P$ and
$\gamma = S + T - 2P$, and let $\theta \ge 1$. For real $\lambda$ let
$p^\lambda_\theta(x) = x^{(\lambda(|\alpha| - \gamma) + (|\alpha| - \beta)\theta)/\beta - 1}
(1 - x)^{\theta - 1}
(|\alpha| x - \beta)^{(\lambda(\gamma - |\alpha| - \beta) - |\alpha|\theta)/\beta - 1}$ on
$\beta / |\alpha| < x \le 1$, extended by $0$, be the unnormalized steady density, and let
$\hat x_\lambda$ be, for all large enough $\lambda$, a point of $[\beta / |\alpha|, 1]$ at which
$p^\lambda_\theta$ attains its maximum over $[\beta / |\alpha|, 1]$ (a modal composition of the
steady density). If $\gamma < 2|\alpha|$, then $\hat x_\lambda \to \gamma / |\alpha| - 1$ as
$\lambda \to \infty$, this limit lies in $(0, 1)$, the composition $x^* = \gamma / (2|\alpha|)$
lies in $[0, 1]$ and maximizes the average group payoff
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$ over $[0, 1]$, where $\pi_C(x) = R x + S (1 - x)$ and
$\pi_D(x) = T x + P (1 - x)$, and the limit is smaller than $x^*$. If $\gamma > 2|\alpha|$, then
$\hat x_\lambda \to 1$ as $\lambda \to \infty$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§5.2, Proposition 5.2, with the ranking of eq. (2.2b) and with $x^*$ from §2.1,
pp. 8–9)][cooney2019multilevel] (not read; unverified). -/
theorem_wanted hawkDove_modalComposition_tendsto {R S T P θ : ℝ}
    (hHD : T > R ∧ R > S ∧ S > P) (hθ : 1 ≤ θ) (m : ℝ → ℝ)
    (hm : ∀ᶠ lam in atTop, m lam ∈ Icc ((S - P) / |R - S - T + P|) 1 ∧
      IsMaxOn (hawkDoveSteadyDensity R S T P lam θ) (Icc ((S - P) / |R - S - T + P|) 1)
        (m lam)) :
    (S + T - 2 * P < 2 * |R - S - T + P| →
        Tendsto m atTop (𝓝 ((S + T - 2 * P) / |R - S - T + P| - 1)) ∧
        (S + T - 2 * P) / |R - S - T + P| - 1 ∈ Ioo (0 : ℝ) 1 ∧
        (S + T - 2 * P) / (2 * |R - S - T + P|) ∈ Icc (0 : ℝ) 1 ∧
        IsMaxOn (groupPayoff R S T P) (Icc 0 1) ((S + T - 2 * P) / (2 * |R - S - T + P|)) ∧
        (S + T - 2 * P) / |R - S - T + P| - 1 < (S + T - 2 * P) / (2 * |R - S - T + P|)) ∧
      (2 * |R - S - T + P| < S + T - 2 * P → Tendsto m atTop (𝓝 1))

/-- **Stag Hunt: any between-group selection leads to full cooperation.** Let $R$, $S$, $T$, $P$
be the payoffs of a Stag Hunt ($R > T > P > S$), let $\lambda > 0$, and let
$(\mu_t)_{t \in \mathbb{R}}$ be a family of probability measures on $\mathbb{R}$ that solves the
two-level replicator equation
$\partial_t f = -\partial_x[x(1-x)(\pi_C(x) - \pi_D(x)) f] + \lambda f [G(x) - \int G f]$ in the
measure-valued sense with initial law $\mu_0$ (for $t \ge 0$ each $\mu_t$ is carried by
$[0, 1]$, the family starts at $\mu_0$, and for every continuously differentiable $\psi$ the map
$t \mapsto \int \psi \, d\mu_t$ has, within $[0, \infty)$, the derivative
$\int \big(x(1-x)(\pi_C(x) - \pi_D(x))\psi'(x) + \lambda (G(x) - \int G \, d\mu_t)\psi(x)\big)
\, d\mu_t(x)$, where $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$). Suppose that $\mu_0$ has a density with respect to
Lebesgue measure and gives positive mass to $[z, 1]$ for every $z < 1$. Then $\mu_t$ converges
weakly to the Dirac mass at $1$ as $t \to \infty$: $\int g \, d\mu_t \to g(1)$ for every
bounded continuous $g : \mathbb{R} \to \mathbb{R}$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§6, Proposition 6.1 with the ranking of eq. (2.2c), stated there for the density
formulation (2.5) and for the Stag Hunt, the coordination games and the Prisoners'
Delight)][cooney2019multilevel] (not read; unverified). -/
theorem_wanted stagHunt_tendsto_diracProba_one {R S T P lam : ℝ}
    (hSH : R > T ∧ T > P ∧ P > S) (hlam : 0 < lam)
    {μ₀ : ProbabilityMeasure ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : IsTwoLevelSolution R S T P lam μ₀ μ) (hdens : (μ₀ : Measure ℝ) ≪ volume)
    (hmass : ∀ z < 1, 0 < (μ₀ : Measure ℝ) (Icc z 1)) :
    Tendsto μ atTop (𝓝 (diracProba 1))

/-- **Anti-coordination games: concentration at the within-group equilibrium.** Let $R$, $S$,
$T$, $P$ be the payoffs of one of the two anti-coordination games $T > S > R > P$ and
$S > T > R > P$, with $\alpha = R - S - T + P$ and $\beta = S - P$, let $\lambda \ge 0$, and let
$(\mu_t)_{t \in \mathbb{R}}$ be a family of probability measures on $\mathbb{R}$ that solves the
two-level replicator equation
$\partial_t f = -\partial_x[x(1-x)(\pi_C(x) - \pi_D(x)) f] + \lambda f [G(x) - \int G f]$ in the
measure-valued sense with initial law $\mu_0$ (for $t \ge 0$ each $\mu_t$ is carried by
$[0, 1]$, the family starts at $\mu_0$, and for every continuously differentiable $\psi$ the map
$t \mapsto \int \psi \, d\mu_t$ has, within $[0, \infty)$, the derivative
$\int \big(x(1-x)(\pi_C(x) - \pi_D(x))\psi'(x) + \lambda (G(x) - \int G \, d\mu_t)\psi(x)\big)
\, d\mu_t(x)$, where $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$). Suppose that the Hölder exponents of $\mu_0$ near
$x = 0$ and near $x = 1$ are positive, where these are the infima, in $[0, \infty]$, of the real
$\Theta \ge 0$ for which $\mu_0([0, y]) / y^\Theta$, respectively $\mu_0([1 - y, 1]) / y^\Theta$
(taken in $[0, \infty]$), has a positive limit in $[0, \infty]$ as $y \to 0^+$ (the infimum of
the empty set being $\infty$). Then $\mu_t$ converges weakly to the Dirac mass at
$\beta / |\alpha|$ as $t \to \infty$: $\int g \, d\mu_t \to g(\beta / |\alpha|)$ for every
bounded continuous $g : \mathbb{R} \to \mathbb{R}$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§6, Proposition 6.2 with Definition 3.1 and eq. (5.4))][cooney2019multilevel]
(not read; unverified). -/
theorem_wanted antiCoordination_tendsto_diracProba_equilibrium {R S T P lam : ℝ}
    (hAC : (T > S ∧ S > R ∧ R > P) ∨ (S > T ∧ T > R ∧ R > P)) (hlam : 0 ≤ lam)
    {μ₀ : ProbabilityMeasure ℝ} {μ : ℝ → ProbabilityMeasure ℝ}
    (hμ : IsTwoLevelSolution R S T P lam μ₀ μ)
    (hζ : 0 < limitHolderExponentNearZero (μ₀ : Measure ℝ))
    (hθ : 0 < limitHolderExponentNearOne (μ₀ : Measure ℝ)) :
    Tendsto μ atTop (𝓝 (diracProba ((S - P) / |R - S - T + P|)))

end Domains.Biology.Dynamics.MultilevelReplicator
