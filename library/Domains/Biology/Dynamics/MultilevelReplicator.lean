/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Multilevel replicator dynamics of two-strategy social dilemmas

Groups of individuals play a symmetric two-strategy game with payoffs `R` (a cooperator meeting a
cooperator), `S` (a cooperator meeting a defector), `T` (a defector meeting a cooperator) and `P`
(a defector meeting a defector). In a group whose fraction of cooperators is `x`, a cooperator
earns `π_C(x) = R x + S (1 - x)` (`cooperatorPayoff`), a defector earns
`π_D(x) = T x + P (1 - x)` (`defectorPayoff`), and the average payoff of the group is
`G(x) = x π_C(x) + (1 - x) π_D(x)` (`groupPayoff`). With `α = R - S - T + P`, `β = S - P` and
`γ = S + T - 2 P`, these are `π_C(x) - π_D(x) = β + α x` (`cooperatorPayoff_sub_defectorPayoff`)
and `G(x) = P + γ x + α x²` (`groupPayoff_eq`).

The distribution of group compositions evolves by the two-level replicator equation
`∂_t f = -∂_x [x (1 - x) (π_C(x) - π_D(x)) f] + λ f (G(x) - ∫ G f)`, whose measure-valued
(weak) solutions are `IsTwoLevelSolution`. The tails of a measure at the full-cooperator and
full-defector compositions are measured by Hölder exponents defined with limits
(`limitHolderExponentNearOne`, `limitHolderExponentNearZero`), together with a regularity
condition on the tail near full cooperation (`HasRegularTailNearOne`), and by variants defined
with upper limits (`holderExponentNearOne`, `holderExponentNearZero`). Near full cooperation
the upper-limit exponent is never larger than the limit-based one
(`holderExponentNearOne_le_limitHolderExponentNearOne`), and both equal `θ` on a tail that is
regular with exponent `θ` (`holderExponentNearOne_eq_of_hasRegularTailNearOne`,
`limitHolderExponentNearOne_eq_of_hasRegularTailNearOne`). When `α < 0`, the average group payoff
is largest at `x* = γ / (2 |α|)` (`groupPayoff_le_groupPayoff_optimum`). For Hawk–Dove payoffs,
`α < 0 < β < |α|` (`hawkDove_parameters`) and every solution of the within-group replicator
equation that starts in `(0, 1)` tends to `β / |α|` (`hawkDove_tendsto_withinGroupEquilibrium`);
for the anti-coordination games, `γ - (β + |α|) = R - S < 0` (`antiCoordination_threshold`).
For the Hawk–Dove game, `hawkDoveSteadyDensity` is an explicit unnormalized steady density and
`hawkDoveSteadyState` the measure with that density divided by its integral, with the conventions
stated in its docstring.

## Implementation notes

* `limitHolderExponentNearOne` and `limitHolderExponentNearZero` count a `Θ` when the quotient
  `μ([1 - y, 1]) / y ^ Θ`, respectively `μ([0, y]) / y ^ Θ`, has a limit in `[0, ∞]` and that
  limit is positive, so an infinite limit counts. `HasRegularTailNearOne μ θ` asks that the
  quotient `μ([1 - y, 1]) / y ^ Θ` tend to `0` for `Θ < θ` and to `∞` for `Θ > θ`. It asks
  nothing at `Θ = θ`: it fixes the exponent without asking for a finite positive limit there,
  that is, without asking for a power law `μ([1 - y, 1]) ∼ C y ^ θ` with `0 < C < ∞`. The
  upper-limit variants are an addition of this file, defined for comparison.
* A measure-valued solution is a family of probability measures on `ℝ` carried by `[0, 1]` for
  `t ≥ 0`, tested against continuously differentiable functions on `ℝ`, so that the weak
  convergence of the family is convergence in Mathlib's topology on `ProbabilityMeasure ℝ`. The
  encoding of measure-valued solutions follows `IsProtocellSolution` of
  `FastSlowProtocellWanted.lean`.
* The definitions are not exposed to importing modules; each has an unfolding lemma
  (`cooperatorPayoff_def`, `defectorPayoff_def`, `groupPayoff_def`, `isTwoLevelSolution_iff`,
  `holderExponentNearOne_def`, `holderExponentNearZero_def`, `limitHolderExponentNearOne_def`,
  `limitHolderExponentNearZero_def`, `hasRegularTailNearOne_iff`, `hawkDoveSteadyDensity_def`,
  `hawkDoveSteadyState_def`).

## References

* [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
  Dilemmas* (§§2, 3.1.3, 3.3, 5 and 6)][cooney2019multilevel] (not read; unverified)
-/

public section

namespace Domains.Biology.Dynamics.MultilevelReplicator

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- **Payoff of a cooperator in a group.** In a group with a fraction $x$ of cooperators, a
cooperator earns $\pi_C(x) = R x + S (1 - x)$, where $R$ is its payoff against a cooperator and
$S$ its payoff against a defector, for all real $R$, $S$ and $x$.

Source: introduced here, for the payoff of a cooperator of [D. B. Cooney, *Analysis of Multilevel
Replicator Dynamics for General Two-Strategy Social Dilemmas* (§2,
eq. (2.3a))][cooney2019multilevel] (not read; unverified), which is stated there for a fraction
$x \in [0, 1]$ of cooperators. -/
def cooperatorPayoff (R S x : ℝ) : ℝ := R * x + S * (1 - x)

-- Unfolds `cooperatorPayoff`.
theorem cooperatorPayoff_def (R S x : ℝ) : cooperatorPayoff R S x = R * x + S * (1 - x) := by
  rw [cooperatorPayoff]

/-- **Payoff of a defector in a group.** In a group with a fraction $x$ of cooperators, a
defector earns $\pi_D(x) = T x + P (1 - x)$, where $T$ is its payoff against a cooperator and
$P$ its payoff against a defector, for all real $T$, $P$ and $x$.

Source: introduced here, for the payoff of a defector of [D. B. Cooney, *Analysis of Multilevel
Replicator Dynamics for General Two-Strategy Social Dilemmas* (§2,
eq. (2.3b))][cooney2019multilevel] (not read; unverified), which is stated there for a fraction
$x \in [0, 1]$ of cooperators. -/
def defectorPayoff (T P x : ℝ) : ℝ := T * x + P * (1 - x)

-- Unfolds `defectorPayoff`.
theorem defectorPayoff_def (T P x : ℝ) : defectorPayoff T P x = T * x + P * (1 - x) := by
  rw [defectorPayoff]

/-- **Average payoff of a group.** For a symmetric two-strategy game with payoffs $R$, $S$, $T$,
$P$ (a cooperator against a cooperator or a defector, a defector against a cooperator or a
defector), the average payoff of a group with a fraction $x$ of cooperators is
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$, with $\pi_C(x) = R x + S (1 - x)$ and
$\pi_D(x) = T x + P (1 - x)$, for all real $R$, $S$, $T$, $P$ and $x$.

Source: introduced here, for the average payoff of a group of [D. B. Cooney, *Analysis of Multilevel
Replicator Dynamics for General Two-Strategy Social Dilemmas* (§2, eq. (2.4))][cooney2019multilevel]
(not read; unverified), which is stated there for a fraction $x \in [0, 1]$ of cooperators. -/
def groupPayoff (R S T P x : ℝ) : ℝ :=
  x * cooperatorPayoff R S x + (1 - x) * defectorPayoff T P x

-- Unfolds `groupPayoff`.
theorem groupPayoff_def (R S T P x : ℝ) :
    groupPayoff R S T P x = x * cooperatorPayoff R S x + (1 - x) * defectorPayoff T P x := by
  rw [groupPayoff]

/-- **Payoff advantage of a cooperator.** For all real payoffs $R$, $S$, $T$, $P$ and every real
$x$, $\pi_C(x) - \pi_D(x) = \beta + \alpha x$, where $\pi_C(x) = R x + S (1 - x)$ and
$\pi_D(x) = T x + P (1 - x)$ are the payoffs of a cooperator and of a defector in a group with a
fraction $x$ of cooperators, $\alpha = R - S - T + P$ and $\beta = S - P$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§2, eq. (2.8))][cooney2019multilevel] (not read; unverified), which states it for a
fraction $x \in [0, 1]$ of cooperators; the case of other real $x$ is derived here. -/
theorem cooperatorPayoff_sub_defectorPayoff (R S T P x : ℝ) :
    cooperatorPayoff R S x - defectorPayoff T P x = (S - P) + (R - S - T + P) * x := by
  unfold cooperatorPayoff defectorPayoff
  ring

/-- **Average group payoff as a quadratic.** For all real payoffs $R$, $S$, $T$, $P$ and every
real $x$, the average payoff $G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$ of a group with a fraction
$x$ of cooperators, where $\pi_C(x) = R x + S (1 - x)$ and $\pi_D(x) = T x + P (1 - x)$, equals
$P + \gamma x + \alpha x^2$ with $\gamma = S + T - 2P$ and $\alpha = R - S - T + P$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§2, eqs. (2.4) and (2.9))][cooney2019multilevel] (not read; unverified), which states it
for a fraction $x \in [0, 1]$ of cooperators; the case of other real $x$ is derived here. -/
theorem groupPayoff_eq (R S T P x : ℝ) :
    groupPayoff R S T P x = P + (S + T - 2 * P) * x + (R - S - T + P) * x ^ 2 := by
  unfold groupPayoff cooperatorPayoff defectorPayoff
  ring

/-- **The group-optimal composition.** Let $R$, $S$, $T$, $P$ be real payoffs with
$\alpha = R - S - T + P < 0$, and let $\gamma = S + T - 2P$. Then the average group payoff
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$, with $\pi_C(x) = R x + S (1 - x)$ and
$\pi_D(x) = T x + P (1 - x)$, satisfies $G(x) \le G(x^*)$ for every real $x$, where
$x^* = \gamma / (2|\alpha|)$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§2.1, pp. 7–9)][cooney2019multilevel] (not read; unverified), which states the maximum at
$x^*$ for $\alpha < 0 < \gamma$ (Case I of the Prisoners' Dilemma, p. 7, and the Hawk–Dove game,
pp. 8–9); the case $\gamma \le 0$ is derived here. -/
theorem groupPayoff_le_groupPayoff_optimum {R S T P : ℝ} (hα : R - S - T + P < 0) (x : ℝ) :
    groupPayoff R S T P x ≤
      groupPayoff R S T P ((S + T - 2 * P) / (2 * |R - S - T + P|)) := by
  rw [groupPayoff_eq, groupPayoff_eq, abs_of_neg hα]
  have ha : 0 < -(R - S - T + P) := neg_pos.2 hα
  set a := -(R - S - T + P) with ha_def
  have hR : R - S - T + P = -a := by rw [ha_def]; ring
  rw [hR]
  set g := S + T - 2 * P
  set m := g / (2 * a) with hm
  have ha0 : a ≠ 0 := ha.ne'
  have hgm : g = 2 * a * m := by
    rw [hm]
    field_simp
  rw [hgm]
  nlinarith [mul_nonneg ha.le (sq_nonneg (x - m))]

/-- **Hawk–Dove parameters.** For the payoffs $R$, $S$, $T$, $P$ of a Hawk–Dove game
($T > R > S > P$), the quantities $\alpha = R - S - T + P$ and $\beta = S - P$ satisfy
$\alpha < 0 < \beta < |\alpha|$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§2.1, p. 8; §3.1.3, p. 12; proof of Lemma 5.1, p. 34)][cooney2019multilevel]
(not read; unverified). -/
theorem hawkDove_parameters {R S T P : ℝ} (hHD : T > R ∧ R > S ∧ S > P) :
    R - S - T + P < 0 ∧ 0 < S - P ∧ S - P < |R - S - T + P| := by
  obtain ⟨h₁, h₂, h₃⟩ := hHD
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_of_neg (by linarith)]
  linarith

/-- **Anti-coordination threshold.** For the payoffs $R$, $S$, $T$, $P$ of either
anti-coordination game, $T > S > R > P$ or $S > T > R > P$, with $\alpha = R - S - T + P$,
$\beta = S - P$ and $\gamma = S + T - 2P$: $\gamma - (\beta + |\alpha|) = R - S$ and $R - S < 0$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§6, Remark 6.2, p. 48)][cooney2019multilevel] (not read; unverified). -/
theorem antiCoordination_threshold {R S T P : ℝ}
    (hAC : (T > S ∧ S > R ∧ R > P) ∨ (S > T ∧ T > R ∧ R > P)) :
    (S + T - 2 * P) - ((S - P) + |R - S - T + P|) = R - S ∧ R - S < 0 := by
  have hα : R - S - T + P < 0 := by
    rcases hAC with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> linarith
  have hRS : R - S < 0 := by
    rcases hAC with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> linarith
  rw [abs_of_neg hα]
  exact ⟨by ring, hRS⟩

/-- **Within-group dynamics of the Hawk–Dove game.** Let $R$, $S$, $T$, $P$ be the payoffs of a
Hawk–Dove game ($T > R > S > P$), with $\alpha = R - S - T + P$ and $\beta = S - P$. Let
$x : \mathbb{R} \to \mathbb{R}$ solve the within-group replicator equation
$x' = x (1 - x) (\pi_C(x) - \pi_D(x))$ on $[0, \infty)$, where $\pi_C(x) = R x + S (1 - x)$
and $\pi_D(x) = T x + P (1 - x)$: at every $t \ge 0$ it has the derivative
$x(t) (1 - x(t)) (\pi_C(x(t)) - \pi_D(x(t)))$ within $[0, \infty)$. If $x(0) \in (0, 1)$, then
$x(t) \to \beta / |\alpha|$ as $t \to \infty$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§2, eq. (2.7) and p. 5; §3.1.3, eq. (3.13), p. 12)][cooney2019multilevel]
(not read; unverified), which states that $\beta / |\alpha|$ is a stable equilibrium of the
Hawk–Dove within-group dynamics and that $0$ and $1$ are unstable; the convergence of every solution
that starts in $(0, 1)$ is derived here. -/
theorem hawkDove_tendsto_withinGroupEquilibrium {R S T P : ℝ} (hHD : T > R ∧ R > S ∧ S > P)
    {x : ℝ → ℝ}
    (hx : IsIntegralCurveOn x
      (fun _ y => y * (1 - y) * (cooperatorPayoff R S y - defectorPayoff T P y)) (Ici 0))
    (hx0 : x 0 ∈ Ioo (0 : ℝ) 1) :
    Tendsto x atTop (𝓝 ((S - P) / |R - S - T + P|)) := by
  obtain ⟨hα, hβ, hβα⟩ := hawkDove_parameters hHD
  have hk : 0 < |R - S - T + P| := abs_pos.2 hα.ne
  set a := (S - P) / |R - S - T + P| with ha_def
  have ha0 : 0 < a := div_pos hβ hk
  have ha1 : a < 1 := (div_lt_one hk).2 hβα
  have hka : |R - S - T + P| * a = S - P := by
    rw [ha_def]
    field_simp
  set F : ℝ → ℝ := fun y => y * (1 - y) * (cooperatorPayoff R S y - defectorPayoff T P y)
    with hF_def
  have hFy : ∀ y, F y = y * (1 - y) * (|R - S - T + P| * (a - y)) := by
    intro y
    simp only [hF_def, cooperatorPayoff_sub_defectorPayoff]
    rw [abs_of_neg hα] at hka ⊢
    rw [← hka]
    ring
  have hFL : LocallyLipschitz F := by
    have hC : ContDiff ℝ 1 F := by
      simp only [hF_def, cooperatorPayoff, defectorPayoff]
      fun_prop
    exact hC.locallyLipschitz
  have hFa : F a = 0 := by
    rw [hFy]
    ring
  rcases le_or_gt (x 0) a with h | h
  · refine (MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ico_pos hFL hx h hFa
      fun y hy => ?_).2.2
    rw [hFy]
    have h₀ : 0 < y := hx0.1.trans_le hy.1
    have h₁ : 0 < 1 - y := by linarith [hy.2]
    exact mul_pos (mul_pos h₀ h₁) (mul_pos hk (sub_pos.2 hy.2))
  · refine (MathlibExt.Analysis.ODE.tendsto_of_forall_mem_Ioc_neg hFL hx h.le hFa
      fun y hy => ?_).2.2
    rw [hFy]
    have h₀ : 0 < y := ha0.trans hy.1
    have h₁ : 0 < 1 - y := by linarith [hy.2, hx0.2]
    exact mul_neg_of_pos_of_neg (mul_pos h₀ h₁) (mul_neg_of_pos_of_neg hk (sub_neg.2 hy.1))

/-- **Measure-valued solution of the two-level replicator equation.** For real payoffs $R$, $S$,
$T$, $P$ and a real relative strength $\lambda$ of between-group competition, a family
$(\mu_t)_{t \in \mathbb{R}}$ of probability measures on $\mathbb{R}$ solves the two-level
replicator equation

$$\partial_t f = -\partial_x\big[x(1-x)(\pi_C(x) - \pi_D(x)) f\big]
  + \lambda f \Big[G(x) - \int G f\Big]$$

in the measure-valued sense, with initial law $\mu_0$, when: for every $t \ge 0$ the measure
$\mu_t$ gives mass $0$ to the complement of $[0, 1]$; the family at $t = 0$ is $\mu_0$; and for
every continuously differentiable $\psi : \mathbb{R} \to \mathbb{R}$ and every $t \ge 0$, the map
$u \mapsto \int \psi \, d\mu_u$ has, at $t$ and within $[0, \infty)$, the derivative

$$\int \Big( x(1-x)\big(\pi_C(x) - \pi_D(x)\big)\,\psi'(x)
  + \lambda\Big(G(x) - \int G \, d\mu_t\Big)\psi(x) \Big)\, d\mu_t(x).$$

Here $\pi_C(x) = R x + S (1 - x)$, $\pi_D(x) = T x + P (1 - x)$ and
$G(x) = x\,\pi_C(x) + (1 - x)\,\pi_D(x)$. Nothing is required of $\mu_t$ for $t < 0$.

Source: introduced here, for the measure-valued formulation of the two-level replicator dynamics in
[D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas*
(§2, eqs. (2.5) and (2.13); Appendix A, eq. (A.1) and Proposition A.1)][cooney2019multilevel]
(not read; unverified), which is stated there for measures on $[0, 1]$ and continuously
differentiable test functions on $[0, 1]$, with $\lambda = w_G \Lambda / w_I$. -/
def IsTwoLevelSolution (R S T P lam : ℝ) (μ₀ : ProbabilityMeasure ℝ)
    (μ : ℝ → ProbabilityMeasure ℝ) : Prop :=
  (∀ t, 0 ≤ t → (μ t : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) ∧ μ 0 = μ₀ ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun u => ∫ x, ψ x ∂(μ u : Measure ℝ))
        (∫ x, (x * (1 - x) * (cooperatorPayoff R S x - defectorPayoff T P x) * deriv ψ x +
          lam * (groupPayoff R S T P x - ∫ y, groupPayoff R S T P y ∂(μ t : Measure ℝ)) *
            ψ x) ∂(μ t : Measure ℝ)) (Ici 0) t

-- Unfolds `IsTwoLevelSolution`.
theorem isTwoLevelSolution_iff {R S T P lam : ℝ} {μ₀ : ProbabilityMeasure ℝ}
    {μ : ℝ → ProbabilityMeasure ℝ} :
    IsTwoLevelSolution R S T P lam μ₀ μ ↔
      (∀ t, 0 ≤ t → (μ t : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) ∧ μ 0 = μ₀ ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ∀ t, 0 ≤ t →
          HasDerivWithinAt (fun u => ∫ x, ψ x ∂(μ u : Measure ℝ))
            (∫ x, (x * (1 - x) * (cooperatorPayoff R S x - defectorPayoff T P x) * deriv ψ x +
              lam * (groupPayoff R S T P x - ∫ y, groupPayoff R S T P y ∂(μ t : Measure ℝ)) *
                ψ x) ∂(μ t : Measure ℝ)) (Ici 0) t :=
  Iff.rfl

/-- **Hölder exponent of a measure near the full-cooperator composition.** For a measure $\mu$ on
$\mathbb{R}$, the Hölder exponent near $x = 1$ is

$$\theta = \inf \Big\{ \Theta \ge 0 : \limsup_{y \to 0^+} \frac{\mu([1 - y, 1])}{y^\Theta} > 0
  \Big\} \in [0, \infty],$$

with the quotient and the upper limit taken in $[0, \infty]$ and the infimum of the empty set
equal to $\infty$.

Source: introduced here, for the Hölder exponent near $x = 1$ of [D. B. Cooney, *Analysis of
Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas* (§3.3,
Definition 3.1)][cooney2019multilevel] (not read; unverified), which is stated there for measures on
$[0, 1]$ and with a limit in place of the upper limit. -/
noncomputable def holderExponentNearOne (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (Θ : ℝ≥0) (_ : 0 < limsup (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
    (𝓝[>] 0)), (Θ : ℝ≥0∞)

-- Unfolds `holderExponentNearOne`.
theorem holderExponentNearOne_def (μ : Measure ℝ) :
    holderExponentNearOne μ = ⨅ (Θ : ℝ≥0) (_ : 0 < limsup
      (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0)), (Θ : ℝ≥0∞) := by
  rw [holderExponentNearOne]

/-- **Hölder exponent of a measure near the full-defector composition.** For a measure $\mu$ on
$\mathbb{R}$, the Hölder exponent near $x = 0$ is

$$\zeta = \inf \Big\{ \Theta \ge 0 : \limsup_{y \to 0^+} \frac{\mu([0, y])}{y^\Theta} > 0
  \Big\} \in [0, \infty],$$

with the quotient and the upper limit taken in $[0, \infty]$ and the infimum of the empty set
equal to $\infty$.

Source: introduced here, for the Hölder exponent near $x = 0$ of [D. B. Cooney, *Analysis of
Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas* (§5.1,
eq. (5.4))][cooney2019multilevel] (not read; unverified), which is stated there for measures on
$[0, 1]$ and with a limit in place of the upper limit. -/
noncomputable def holderExponentNearZero (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (Θ : ℝ≥0) (_ : 0 < limsup (fun y : ℝ => μ (Icc 0 y) / ENNReal.ofReal (y ^ (Θ : ℝ)))
    (𝓝[>] 0)), (Θ : ℝ≥0∞)

-- Unfolds `holderExponentNearZero`.
theorem holderExponentNearZero_def (μ : Measure ℝ) :
    holderExponentNearZero μ = ⨅ (Θ : ℝ≥0) (_ : 0 < limsup
      (fun y : ℝ => μ (Icc 0 y) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0)), (Θ : ℝ≥0∞) := by
  rw [holderExponentNearZero]

/-- **Hölder exponent of a measure near full cooperation.** For a measure $\mu$ on $\mathbb{R}$,
the Hölder exponent near $x = 1$ is the infimum, in $[0, \infty]$, of the real numbers
$\Theta \ge 0$ for which the quotient $\mu([1 - y, 1]) / y^\Theta$, taken in $[0, \infty]$, has a
limit in $[0, \infty]$ as $y \to 0^+$ and that limit is positive; the infimum of the empty set is
$\infty$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§3.3, Definition 3.1, eq. (3.29), whose limit is counted as positive also when it is
infinite, as in the proof of Proposition 3.1, p. 20)][cooney2019multilevel] (not read; unverified),
which is stated there for measures on $[0, 1]$. -/
noncomputable def limitHolderExponentNearOne (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (Θ : ℝ≥0) (_ : ∃ L : ℝ≥0∞, 0 < L ∧
    Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0) (𝓝 L)),
    (Θ : ℝ≥0∞)

-- Unfolds `limitHolderExponentNearOne`.
theorem limitHolderExponentNearOne_def (μ : Measure ℝ) :
    limitHolderExponentNearOne μ = ⨅ (Θ : ℝ≥0) (_ : ∃ L : ℝ≥0∞, 0 < L ∧
      Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0) (𝓝 L)),
      (Θ : ℝ≥0∞) := by
  rw [limitHolderExponentNearOne]

/-- **Hölder exponent of a measure near full defection.** For a measure $\mu$ on $\mathbb{R}$, the
Hölder exponent near $x = 0$ is the infimum, in $[0, \infty]$, of the real numbers $\Theta \ge 0$
for which the quotient $\mu([0, y]) / y^\Theta$, taken in $[0, \infty]$, has a limit in
$[0, \infty]$ as $y \to 0^+$ and that limit is positive; the infimum of the empty set is $\infty$.

Source: [D. B. Cooney, *Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social
Dilemmas* (§5.1, eq. (5.4), the analogue near $x = 0$ of Definition 3.1)][cooney2019multilevel]
(not read; unverified), which is stated there for an initial measure on $[0, 1]$. -/
noncomputable def limitHolderExponentNearZero (μ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (Θ : ℝ≥0) (_ : ∃ L : ℝ≥0∞, 0 < L ∧
    Tendsto (fun y : ℝ => μ (Icc 0 y) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0) (𝓝 L)),
    (Θ : ℝ≥0∞)

-- Unfolds `limitHolderExponentNearZero`.
theorem limitHolderExponentNearZero_def (μ : Measure ℝ) :
    limitHolderExponentNearZero μ = ⨅ (Θ : ℝ≥0) (_ : ∃ L : ℝ≥0∞, 0 < L ∧
      Tendsto (fun y : ℝ => μ (Icc 0 y) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0) (𝓝 L)),
      (Θ : ℝ≥0∞) := by
  rw [limitHolderExponentNearZero]

/-- **Regular tail near full cooperation.** A measure $\mu$ on $\mathbb{R}$ has a regular tail with
exponent $\theta \in [0, \infty]$ near $x = 1$ when, as $y \to 0^+$, the quotient
$\mu([1 - y, 1]) / y^\Theta$, taken in $[0, \infty]$, tends to $0$ for every real
$\Theta \ge 0$ with $\Theta < \theta$ and tends to $\infty$ for every real $\Theta > \theta$.
Nothing is asked at $\Theta = \theta$: the quotient need not have a finite positive limit there.

Source: introduced here, for the assumption on an initial measure with Hölder exponent $\theta$ near
$x = 1$ in the proof of Proposition 3.1 of [D. B. Cooney, *Analysis of Multilevel Replicator
Dynamics for General Two-Strategy Social Dilemmas* (§3.3, pp. 19–20)][cooney2019multilevel]
(not read; unverified), which is stated there for a finite exponent $\theta$ and with
$\Theta \ge \theta$ in place of $\Theta > \theta$ for the infinite limit. -/
def HasRegularTailNearOne (μ : Measure ℝ) (θ : ℝ≥0∞) : Prop :=
  ∀ Θ : ℝ≥0,
    ((Θ : ℝ≥0∞) < θ → Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
      (𝓝[>] 0) (𝓝 0)) ∧
    (θ < Θ → Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
      (𝓝[>] 0) (𝓝 ⊤))

-- Unfolds `HasRegularTailNearOne`.
theorem hasRegularTailNearOne_iff {μ : Measure ℝ} {θ : ℝ≥0∞} :
    HasRegularTailNearOne μ θ ↔ ∀ Θ : ℝ≥0,
      ((Θ : ℝ≥0∞) < θ → Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
        (𝓝[>] 0) (𝓝 0)) ∧
      (θ < Θ → Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ)))
        (𝓝[>] 0) (𝓝 ⊤)) :=
  Iff.rfl

/-- **Upper-limit and limit-based Hölder exponents.** For every measure $\mu$ on $\mathbb{R}$, the
Hölder exponent of $\mu$ near $x = 1$ defined with upper limits,
$\inf\{\Theta \ge 0 : \limsup_{y \to 0^+} \mu([1 - y, 1]) / y^\Theta > 0\}$, is at most the one
defined with limits, the infimum of the $\Theta \ge 0$ for which $\mu([1 - y, 1]) / y^\Theta$ has a
positive limit in $[0, \infty]$ as $y \to 0^+$ (quotients taken in $[0, \infty]$).

Source: derived here. -/
theorem holderExponentNearOne_le_limitHolderExponentNearOne (μ : Measure ℝ) :
    holderExponentNearOne μ ≤ limitHolderExponentNearOne μ := by
  unfold holderExponentNearOne limitHolderExponentNearOne
  refine le_iInf₂ fun Θ hΘ => iInf₂_le Θ ?_
  obtain ⟨L, hL, hT⟩ := hΘ
  rwa [hT.limsup_eq]

/-- **Limit-based Hölder exponent of a regular tail.** If a measure $\mu$ on $\mathbb{R}$ has a
regular tail with exponent $\theta \in [0, \infty]$ near $x = 1$, that is, $\mu([1 - y, 1]) /
y^\Theta$ (taken in $[0, \infty]$) tends to $0$ as $y \to 0^+$ for every real $0 \le \Theta <
\theta$ and to $\infty$ for every real $\Theta > \theta$, then its Hölder exponent near $x = 1$
defined with limits, the infimum of the $\Theta \ge 0$ for which that quotient has a positive
limit in $[0, \infty]$, is $\theta$.

Source: derived here. -/
theorem limitHolderExponentNearOne_eq_of_hasRegularTailNearOne {μ : Measure ℝ} {θ : ℝ≥0∞}
    (h : HasRegularTailNearOne μ θ) : limitHolderExponentNearOne μ = θ := by
  unfold limitHolderExponentNearOne
  refine le_antisymm ?_ (le_iInf₂ fun Θ hΘ => ?_)
  · have key : ∀ Θ : ℝ≥0, θ < Θ → (⨅ (Θ : ℝ≥0) (_ : ∃ L : ℝ≥0∞, 0 < L ∧
        Tendsto (fun y : ℝ => μ (Icc (1 - y) 1) / ENNReal.ofReal (y ^ (Θ : ℝ))) (𝓝[>] 0)
          (𝓝 L)), (Θ : ℝ≥0∞)) ≤ Θ :=
      fun Θ hΘ => iInf₂_le Θ ⟨⊤, ENNReal.zero_lt_top, (h Θ).2 hΘ⟩
    rcases eq_top_or_lt_top θ with hθ | hθ
    · rw [hθ]
      exact le_top
    · lift θ to ℝ≥0 using hθ.ne
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      exact_mod_cast key (θ + ε) (by exact_mod_cast lt_add_of_pos_right θ hε)
  · obtain ⟨L, hL, hT⟩ := hΘ
    by_contra hlt
    exact hL.ne' (tendsto_nhds_unique hT ((h Θ).1 (not_le.1 hlt)))

/-- **Upper-limit Hölder exponent of a regular tail.** If a measure $\mu$ on $\mathbb{R}$ has a
regular tail with exponent $\theta \in [0, \infty]$ near $x = 1$, that is, $\mu([1 - y, 1]) /
y^\Theta$ (taken in $[0, \infty]$) tends to $0$ as $y \to 0^+$ for every real $0 \le \Theta <
\theta$ and to $\infty$ for every real $\Theta > \theta$, then its Hölder exponent near $x = 1$
defined with upper limits, $\inf\{\Theta \ge 0 : \limsup_{y \to 0^+} \mu([1 - y, 1]) /
y^\Theta > 0\}$, is $\theta$.

Source: derived here. -/
theorem holderExponentNearOne_eq_of_hasRegularTailNearOne {μ : Measure ℝ} {θ : ℝ≥0∞}
    (h : HasRegularTailNearOne μ θ) : holderExponentNearOne μ = θ := by
  refine le_antisymm ((holderExponentNearOne_le_limitHolderExponentNearOne μ).trans
    (limitHolderExponentNearOne_eq_of_hasRegularTailNearOne h).le) ?_
  unfold holderExponentNearOne
  refine le_iInf₂ fun Θ hΘ => ?_
  by_contra hlt
  rw [((h Θ).1 (not_le.1 hlt)).limsup_eq] at hΘ
  exact lt_irrefl 0 hΘ

/-- **Unnormalized steady density of the Hawk–Dove multilevel dynamics.** For real payoffs $R$,
$S$, $T$, $P$, write $\alpha = R - S - T + P$, $\beta = S - P$ and $\gamma = S + T - 2P$. For
real $\lambda$ and $\theta$, the function $p^\lambda_\theta$ is

$$p^\lambda_\theta(x) = x^{\frac{\lambda(|\alpha| - \gamma) + (|\alpha| - \beta)\theta}{\beta} - 1}
  (1 - x)^{\theta - 1}
  (|\alpha| x - \beta)^{\frac{\lambda(\gamma - |\alpha| - \beta) - |\alpha|\theta}{\beta} - 1}$$

for $\beta / |\alpha| < x \le 1$ and $p^\lambda_\theta(x) = 0$ for every other real $x$, with
$u / 0$ read as $0$ (so for $\beta = 0$ both exponents with denominator $\beta$ are $-1$, and for
$\alpha = 0$ the condition reads $0 < x \le 1$). Powers are real powers: $u^v = e^{v \log u}$ for
$u > 0$, $0^v = 0$ for $v \ne 0$, $0^0 = 1$, and $u^v = |u|^v \cos(\pi v)$ for $u < 0$.

Source: introduced here, for the steady-state density $p^\lambda_\theta$ of [D. B. Cooney, *Analysis
of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas* (§5.2,
eq. (5.16))][cooney2019multilevel] (not read; unverified), which is stated there, with its
normalizing constant, for Hawk–Dove payoffs ($T > R > S > P$). -/
noncomputable def hawkDoveSteadyDensity (R S T P lam θ x : ℝ) : ℝ :=
  if (S - P) / |R - S - T + P| < x ∧ x ≤ 1 then
    x ^ ((lam * (|R - S - T + P| - (S + T - 2 * P)) + (|R - S - T + P| - (S - P)) * θ) /
        (S - P) - 1) *
      (1 - x) ^ (θ - 1) *
      (|R - S - T + P| * x - (S - P)) ^
        ((lam * ((S + T - 2 * P) - |R - S - T + P| - (S - P)) - |R - S - T + P| * θ) /
          (S - P) - 1)
  else 0

-- Unfolds `hawkDoveSteadyDensity`.
theorem hawkDoveSteadyDensity_def (R S T P lam θ x : ℝ) :
    hawkDoveSteadyDensity R S T P lam θ x =
      if (S - P) / |R - S - T + P| < x ∧ x ≤ 1 then
        x ^ ((lam * (|R - S - T + P| - (S + T - 2 * P)) + (|R - S - T + P| - (S - P)) * θ) /
            (S - P) - 1) *
          (1 - x) ^ (θ - 1) *
          (|R - S - T + P| * x - (S - P)) ^
            ((lam * ((S + T - 2 * P) - |R - S - T + P| - (S - P)) - |R - S - T + P| * θ) /
              (S - P) - 1)
      else 0 := by
  rw [hawkDoveSteadyDensity]

/-- **Steady state of the Hawk–Dove multilevel dynamics.** For real payoffs $R$, $S$, $T$, $P$
and real $\lambda$, $\theta$, this is the measure on $\mathbb{R}$ with density
$p^\lambda_\theta(x) / Z$ with respect to Lebesgue measure, where $p^\lambda_\theta$ is the
unnormalized steady density
$x^{\frac{\lambda(|\alpha| - \gamma) + (|\alpha| - \beta)\theta}{\beta} - 1} (1 - x)^{\theta - 1}
(|\alpha| x - \beta)^{\frac{\lambda(\gamma - |\alpha| - \beta) - |\alpha|\theta}{\beta} - 1}$ on
$\beta / |\alpha| < x \le 1$ (and $0$ elsewhere), with $\alpha = R - S - T + P$, $\beta = S - P$
and $\gamma = S + T - 2P$, and $Z = \int_{\mathbb{R}} p^\lambda_\theta$ is its Lebesgue integral;
the density is read as $0$ where this quotient is negative, the integral $Z$ is $0$ when
$p^\lambda_\theta$ is not integrable, and $u / 0 = 0$.

Source: introduced here, for the normalized steady-state density of [D. B. Cooney, *Analysis of
Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas* (§5.2, eq. (5.16) and
Conjecture 5.1)][cooney2019multilevel] (not read; unverified), which is stated there for Hawk–Dove
payoffs ($T > R > S > P$) above the threshold
$\lambda(\gamma - (\beta + |\alpha|)) > |\alpha|\theta$. -/
noncomputable def hawkDoveSteadyState (R S T P lam θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal (hawkDoveSteadyDensity R S T P lam θ x /
      ∫ y, hawkDoveSteadyDensity R S T P lam θ y)

-- Unfolds `hawkDoveSteadyState`.
theorem hawkDoveSteadyState_def (R S T P lam θ : ℝ) :
    hawkDoveSteadyState R S T P lam θ = volume.withDensity fun x =>
      ENNReal.ofReal (hawkDoveSteadyDensity R S T P lam θ x /
        ∫ y, hawkDoveSteadyDensity R S T P lam θ y) := by
  rw [hawkDoveSteadyState]

end Domains.Biology.Dynamics.MultilevelReplicator
