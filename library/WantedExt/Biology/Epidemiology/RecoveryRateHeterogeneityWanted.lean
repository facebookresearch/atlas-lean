/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.RecoveryRateHeterogeneity

/-!
# Herd immunity in trait-heterogeneous SIR and SEIR models

* `sir_hasHerdImmunity_iff`: the statement that, on a probability space of traits, a solution of
  the trait-heterogeneous SIR model
  (`Domains.Biology.Epidemiology.RecoveryRateHeterogeneity.IsSIRSolution`) with jointly measurable
  transmission rates between two positive bounds, measurable nonnegative recovery rates, no
  recovered individuals at time $0$ and positive average susceptible and infectious probabilities
  at time $0$ has the herd immunity property exactly when the mean recovery time
  $\int_\Omega d\mu/\gamma$ is finite.
* `seir_hasHerdImmunity_iff`: the statement that the same equivalence holds for the
  trait-heterogeneous SEIR model, with measurable exit rates from the exposed class between two
  positive bounds and a positive average exposed or infectious probability at time $0$.
-/

public section

namespace WantedExt.Biology.Epidemiology.RecoveryRateHeterogeneityWanted

open Domains.Biology.Epidemiology.RecoveryRateHeterogeneity
open MeasureTheory

/-- **Herd immunity in the trait-heterogeneous SIR model.** Let $(\Omega, \mu)$ be a probability
space of individual traits, let $\beta(x, y)$ be the rate at which a susceptible with trait $x$ is
infected by infectives with trait $y$, jointly measurable with
$0 < \beta_{\min} \le \beta(x, y) \le \beta_{\max}$, and let $\gamma(x) \ge 0$ be the recovery rate
of trait $x$, measurable. Let $S(t, x)$, $I(t, x)$, $R(t, x)$ be a solution of the
trait-heterogeneous SIR model: for every trait $x$ they are the nonnegative probabilities, adding
up to $1$, that an individual of trait $x$ is susceptible, infectious or recovered at time
$t \ge 0$, they are measurable in $x$, and

$$\partial_t S(t,x) = -S(t,x)\int_\Omega \beta(x,y)I(t,y)\,d\mu(y), \qquad
\partial_t R(t,x) = \gamma(x)I(t,x),$$

$$\partial_t I(t,x) = S(t,x)\int_\Omega \beta(x,y)I(t,y)\,d\mu(y) - \gamma(x)I(t,x).$$

Assume that the population averages $S(t) = \int_\Omega S(t, x)\,d\mu(x)$, and likewise $I(t)$ and
$R(t)$, satisfy $R(0) = 0$, $I(0) > 0$ and $S(0) > 0$. The measurability of $\beta$ and $\gamma$ is
assumed here.

G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity* (Definition 1,
Lemma 2, Propositions 3 and 5) (not read; unverified), as the page credits it, states that the
herd immunity property, a positive limit $S(\infty) = \lim_{t \to \infty} S(t) > 0$, then holds
if and only if the mean recovery time is finite,

$$\int_\Omega \frac{d\mu(x)}{\gamma(x)} < \infty,$$

with $1/\gamma = +\infty$ where $\gamma = 0$.

Source: as stated on the repository page [Herd immunity in trait-heterogeneous SIR and SEIR models
holds iff the mean recovery time is
finite](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-models-with-heterogeneous-recovery-rates/herd-immunity-iff-finite-mean-recovery-time.md),
which credits [G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity*
(Definition 1, Lemma 2, Propositions 3 and 5)][turinici2025impact]
(not read; unverified). -/
theorem_wanted sir_hasHerdImmunity_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Ω → Ω → ℝ} {γ : Ω → ℝ} {βmin βmax : ℝ}
    (hβ : Measurable (Function.uncurry β)) (hβmin : 0 < βmin)
    (hβbounds : ∀ x y, βmin ≤ β x y ∧ β x y ≤ βmax) (hγ : Measurable γ) (hγnonneg : ∀ x, 0 ≤ γ x)
    {S I R : ℝ → Ω → ℝ} (hsol : IsSIRSolution μ β γ S I R) (hR0 : ∫ x, R 0 x ∂μ = 0)
    (hI0 : 0 < ∫ x, I 0 x ∂μ) (hS0 : 0 < ∫ x, S 0 x ∂μ) :
    HasHerdImmunity μ S ↔ ∫⁻ x, (ENNReal.ofReal (γ x))⁻¹ ∂μ < ⊤

/-- **Herd immunity in the trait-heterogeneous SEIR model.** Let $(\Omega, \mu)$ be a probability
space of individual traits, let $\beta(x, y)$ be the rate at which a susceptible with trait $x$ is
infected by infectives with trait $y$, jointly measurable with
$0 < \beta_{\min} \le \beta(x, y) \le \beta_{\max}$, let $\alpha(x)$ be the rate at which an exposed
individual of trait $x$ becomes infectious, measurable with
$0 < \alpha_{\min} \le \alpha(x) \le \alpha_{\max}$, and let $\gamma(x) \ge 0$ be the recovery rate
of trait $x$, measurable. Let $S(t, x)$, $E(t, x)$, $I(t, x)$, $R(t, x)$ be a solution of the
trait-heterogeneous SEIR model: for every trait $x$ they are the nonnegative probabilities, adding
up to $1$, that an individual of trait $x$ is susceptible, exposed, infectious or recovered at time
$t \ge 0$, they are measurable in $x$, and, with the force of infection
$\lambda(t, x) = \int_\Omega \beta(x,y)I(t,y)\,d\mu(y)$,

$$\partial_t S = -S\lambda, \qquad \partial_t E = S\lambda - \alpha E, \qquad
\partial_t I = \alpha E - \gamma I, \qquad \partial_t R = \gamma I.$$

Assume that the population averages $S(t) = \int_\Omega S(t, x)\,d\mu(x)$, and likewise $E(t)$,
$I(t)$ and $R(t)$, satisfy $R(0) = 0$, $E(0) + I(0) > 0$ and $S(0) > 0$. The measurability of
$\beta$, $\alpha$ and $\gamma$ is assumed here.

G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity* (Definition 1,
Lemma 2, Propositions 3 and 5) (not read; unverified), as the page credits it, states that the
herd immunity property, a positive limit $S(\infty) = \lim_{t \to \infty} S(t) > 0$, then holds
if and only if the mean recovery time is finite,

$$\int_\Omega \frac{d\mu(x)}{\gamma(x)} < \infty,$$

with $1/\gamma = +\infty$ where $\gamma = 0$.

Source: as stated on the repository page [Herd immunity in trait-heterogeneous SIR and SEIR models
holds iff the mean recovery time is
finite](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-models-with-heterogeneous-recovery-rates/herd-immunity-iff-finite-mean-recovery-time.md),
which credits [G. Turinici, *The impact of recovery rate heterogeneity in achieving herd immunity*
(Definition 1, Lemma 2, Propositions 3 and 5)][turinici2025impact]
(not read; unverified). -/
theorem_wanted seir_hasHerdImmunity_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {β : Ω → Ω → ℝ} {α γ : Ω → ℝ} {βmin βmax αmin αmax : ℝ}
    (hβ : Measurable (Function.uncurry β)) (hβmin : 0 < βmin)
    (hβbounds : ∀ x y, βmin ≤ β x y ∧ β x y ≤ βmax) (hα : Measurable α) (hαmin : 0 < αmin)
    (hαbounds : ∀ x, αmin ≤ α x ∧ α x ≤ αmax) (hγ : Measurable γ) (hγnonneg : ∀ x, 0 ≤ γ x)
    {S E I R : ℝ → Ω → ℝ} (hsol : IsSEIRSolution μ β α γ S E I R) (hR0 : ∫ x, R 0 x ∂μ = 0)
    (hEI0 : 0 < ∫ x, (E 0 x + I 0 x) ∂μ) (hS0 : 0 < ∫ x, S 0 x ∂μ) :
    HasHerdImmunity μ S ↔ ∫⁻ x, (ENNReal.ofReal (γ x))⁻¹ ∂μ < ⊤

end WantedExt.Biology.Epidemiology.RecoveryRateHeterogeneityWanted
