/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Predictable

/-!
# Discounted wealth and arbitrage of the first kind

The stochastic integral against a discounted price is a parameter, not a construction.
Given an integration domain and its gain process, the definitions specify admissible wealth,
equivalent local martingale deflators, and absence of arbitrage of the first kind.

All of these notions are relative to the supplied model. The laws of `IntegrationModel` do not
determine the domain or the gain from the price, and no instance given by the stochastic integral
of a semimartingale is verified here. So the predicates below must not be identified with the
source's, which depend on the price alone.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SemimartingaleMarket

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- A process agrees with its stopped path at every time outside a single null set.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.1, p. 653)][kardaras2012marketviability]. -/
def StaysAtHorizon (μ : Measure Ω) (τ : Ω → WithTop ℝ≥0) (X : (ℝ≥0 → Ω → ℝ)) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t, stoppedProcess X τ t ω = X t ω

/-- A supplied integration model for a price `S` gives a domain and a cumulative gain.
For predictable integrands in its domain the gain is adapted and, almost surely, starts
at zero and is stopped at `τ`. Almost surely, a constant holding earns that constant
times the price change. Gain values outside the domain do not affect admissibility or
the market predicates.

The laws do not determine the domain or the gain from `S`. The intended instance is the
source's stochastic integral for a semimartingale `S`, but this interface neither
constructs nor verifies it, so what is defined from a model is relative to that model.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§§2.1–2.2 and Eq. (2.1), p. 653)][kardaras2012marketviability]. The parameterization
and explicit laws are derived here. -/
structure IntegrationModel (ℱ : Filtration ℝ≥0 m) (μ : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) (S : (ℝ≥0 → Ω → ℝ)) where
  /-- Membership in the supplied domain of integration against the price. -/
  integrable : (ℝ≥0 → Ω → ℝ) → Prop
  /-- Cumulative discounted gain for strategies in the domain. -/
  gain : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ)
  /-- Constant holdings belong to the integration domain. -/
  integrable_const : ∀ c : ℝ, integrable (fun _ _ => c)
  /-- Almost surely, a constant holding earns its size times the change in price. -/
  gain_const : ∀ c : ℝ, ∀ᵐ ω ∂μ, ∀ t, gain (fun _ _ => c) t ω = c * (S t ω - S 0 ω)
  /-- The gain from a predictable integrable strategy is adapted. -/
  gain_adapted : ∀ θ, IsStronglyPredictable ℱ θ → integrable θ → StronglyAdapted ℱ (gain θ)
  /-- Almost surely, a predictable integrable strategy starts with zero cumulative gain. -/
  gain_zero_time : ∀ θ, IsStronglyPredictable ℱ θ → integrable θ → ∀ᵐ ω ∂μ, gain θ 0 ω = 0
  /-- Almost surely, a predictable integrable strategy's gain stops at the horizon. -/
  gain_stopped : ∀ θ, IsStronglyPredictable ℱ θ → integrable θ → StaysAtHorizon μ τ (gain θ)

/-- A constant price admits an integration model with all predictable strategies
integrable and every gain zero. In particular the integration laws are satisfiable.

Source: derived here from [Kardaras, *Market viability via absence of arbitrage of
 the first kind* (§2.2, Eq. (2.1), p. 653)][kardaras2012marketviability] for a price
with no change. -/
def IntegrationModel.constantPrice (ℱ : Filtration ℝ≥0 m) (μ : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) (c : ℝ) : IntegrationModel ℱ μ τ (fun _ _ => c) where
  integrable _ := True
  gain _ _ _ := 0
  integrable_const _ := trivial
  gain_const _ := ae_of_all _ fun _ _ => by simp
  gain_adapted _ _ _ := stronglyAdapted_const _ _
  gain_zero_time _ _ _ := ae_of_all _ fun _ => rfl
  gain_stopped _ _ _ := ae_of_all _ fun _ _ => rfl

/-- A market has a probability measure and a right-continuous filtration that is
trivial at zero modulo that measure. It has an almost surely finite stopping horizon with
the ambient sigma algebra and a discounted price that is almost surely stopped there.

The integration model for the price is a parameter. The intended instance is the
source's stochastic integral for a semimartingale price, but this definition neither
constructs nor verifies it. Every notion defined from a market is relative to the
supplied model.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§§2.1–2.2 and Eq. (2.1), p. 653)][kardaras2012marketviability]. -/
structure Market (Ω : Type*) [m : MeasurableSpace Ω] where
  /-- The real-world probability measure. -/
  measure : Measure Ω
  /-- The measure has total mass one. -/
  probability : IsProbabilityMeasure measure
  /-- Market information indexed by time. -/
  filtration : Filtration ℝ≥0 m
  /-- The filtration is right-continuous. -/
  rightContinuous : filtration.IsRightContinuous
  /-- Each initially measurable event has probability zero or one. -/
  initialTrivial : ∀ E, MeasurableSet[filtration 0] E → measure E = 0 ∨ measure E = 1
  /-- The possibly random trading horizon. -/
  horizon : Ω → WithTop ℝ≥0
  /-- The horizon is a stopping time. -/
  horizonStopping : IsStoppingTime filtration horizon
  /-- The horizon is finite almost surely. -/
  horizonFinite : ∀ᵐ ω ∂measure, horizon ω ≠ ⊤
  /-- The information at the horizon is the ambient sigma algebra. -/
  horizonFull : horizonStopping.measurableSpace = m
  /-- The discounted price of the security. -/
  price : (ℝ≥0 → Ω → ℝ)
  /-- The price paths are stopped at the horizon almost surely. -/
  priceStopped : StaysAtHorizon measure horizon price
  /-- The supplied integration model for this specific price and horizon. -/
  integration : IntegrationModel filtration measure horizon price

namespace Market

variable (M : Market Ω)

/-- A strategy must be predictable and integrable against the price under the model.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.2, p. 653)][kardaras2012marketviability]. -/
def IsStrategy (θ : (ℝ≥0 → Ω → ℝ)) : Prop :=
  IsStronglyPredictable M.filtration θ ∧ M.integration.integrable θ

/-- Wealth is initial capital plus the gain given by the supplied integration model.
The formula is used for predictable integrable strategies.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.2, Eq. (2.1), p. 653)][kardaras2012marketviability]. -/
def wealth (x : ℝ) (θ : (ℝ≥0 → Ω → ℝ)) : (ℝ≥0 → Ω → ℝ) :=
  fun t ω => x + M.integration.gain θ t ω

/-- Relative to the supplied integration model, an admissible strategy is predictable and
integrable, with nonnegative wealth at every time outside a single null set.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.2, p. 653)][kardaras2012marketviability]. -/
def IsAdmissible (x : ℝ) (θ : (ℝ≥0 → Ω → ℝ)) : Prop :=
  M.IsStrategy θ ∧ ∀ᵐ ω ∂M.measure, ∀ t, 0 ≤ M.wealth x θ t ω

/-- The class of nonnegative wealth processes of the supplied model consists of adapted
versions of wealth from some admissible strategy and initial capital. Path equality uses
one null set.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§§2.1–2.2, p. 653)][kardaras2012marketviability]. -/
def wealthProcesses : Set ((ℝ≥0 → Ω → ℝ)) :=
  {X | StronglyAdapted M.filtration X ∧ ∃ x θ, M.IsAdmissible x θ ∧
    ∀ᵐ ω ∂M.measure, ∀ t, X t ω = M.wealth x θ t ω}

/-- The wealth generated by an admissible strategy belongs to the nonnegative
wealth class. Its adaptedness follows from the integration model's gain law.

Source: derived here from [Kardaras, *Market viability via absence of arbitrage of
 the first kind* (§2.2 and Eq. (2.1), p. 653)][kardaras2012marketviability]. -/
lemma wealth_mem_wealthProcesses {x : ℝ} {θ : (ℝ≥0 → Ω → ℝ)} (hθ : M.IsAdmissible x θ) :
    M.wealth x θ ∈ M.wealthProcesses := by
  have ha := M.integration.gain_adapted θ hθ.1.1 hθ.1.2
  exact ⟨(stronglyAdapted_const M.filtration x).add ha, x, θ, hθ, ae_of_all _ fun _ _ => rfl⟩

/-- An equivalent local martingale deflator for the supplied integration model is stopped
at the horizon, nonnegative, equal to one initially, and strictly positive at the horizon,
all almost surely. Its product with every nonnegative wealth process of the model is
locally a martingale. The predicate depends on the supplied domain and gains, not on the
price alone.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§§2.1 and 2.3, p. 653)][kardaras2012marketviability]. -/
def IsEquivalentLocalMartingaleDeflator (Z : (ℝ≥0 → Ω → ℝ)) : Prop :=
  StaysAtHorizon M.measure M.horizon Z ∧
  (∀ᵐ ω ∂M.measure, (∀ t, 0 ≤ Z t ω) ∧ Z 0 ω = 1 ∧ 0 < stoppedValue Z M.horizon ω) ∧
  ∀ X ∈ M.wealthProcesses,
    Locally (fun Y => Martingale Y M.filtration M.measure) M.filtration (Z * X) M.measure

/-- Relative to the supplied integration model, an arbitrage of the first kind is an almost
surely nonnegative terminal-measurable payoff that is strictly positive with positive
probability and can be superhedged almost surely by an admissible strategy from every
strictly positive initial capital.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.4, p. 653)][kardaras2012marketviability]. -/
def IsArbitrageOfFirstKind (ξ : Ω → ℝ) : Prop :=
  Measurable[M.horizonStopping.measurableSpace] ξ ∧
  (∀ᵐ ω ∂M.measure, 0 ≤ ξ ω) ∧ 0 < M.measure {ω | 0 < ξ ω} ∧
  ∀ x > 0, ∃ θ, M.IsAdmissible x θ ∧ ξ ≤ᵐ[M.measure] stoppedValue (M.wealth x θ) M.horizon

/-- Condition NA₁ for the supplied integration model is the absence of any arbitrage of the
first kind relative to it.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.4, p. 653)][kardaras2012marketviability]. -/
def NA1 : Prop := ¬ ∃ ξ, M.IsArbitrageOfFirstKind ξ

/-- The wealth of an admissible strategy starts at the specified capital almost surely.

Source: derived here from [Kardaras, *Market viability via absence of arbitrage of
 the first kind* (§2.2, Eq. (2.1), p. 653)][kardaras2012marketviability]. -/
lemma wealth_initial {x : ℝ} {θ : (ℝ≥0 → Ω → ℝ)} (hθ : M.IsAdmissible x θ) :
    ∀ᵐ ω ∂M.measure, M.wealth x θ 0 ω = x := by
  filter_upwards [M.integration.gain_zero_time θ hθ.1.1 hθ.1.2] with ω hω
  simp [wealth, hω]

/-- Almost surely, the wealth of an admissible strategy is stopped at the market horizon.

Source: derived here from [Kardaras, *Market viability via absence of arbitrage of
 the first kind* (§§2.1–2.2 and Eq. (2.1), p. 653)][kardaras2012marketviability]. -/
lemma wealth_stopped {x : ℝ} {θ : (ℝ≥0 → Ω → ℝ)} (hθ : M.IsAdmissible x θ) :
    StaysAtHorizon M.measure M.horizon (M.wealth x θ) := by
  filter_upwards [M.integration.gain_stopped θ hθ.1.1 hθ.1.2] with ω hω t
  exact congrArg (x + ·) (hω t)

/-- Holding nonnegative initial capital in cash by taking the zero strategy is admissible.

Source: derived here from [Kardaras, *Market viability via absence of arbitrage of
 the first kind* (§§2.2–2.3, Eq. (2.1) and unit cash, p. 653)][kardaras2012marketviability]. -/
lemma cash_admissible {x : ℝ} (hx : 0 ≤ x) : M.IsAdmissible x (fun _ _ => 0) := by
  have hp : IsStronglyPredictable M.filtration (fun _ _ => (0 : ℝ)) := stronglyMeasurable_const
  refine ⟨⟨hp, M.integration.integrable_const 0⟩, ?_⟩
  filter_upwards [M.integration.gain_const 0] with ω hω t
  simpa [wealth, hω t] using hx

/-- One unit of cash belongs to the class of nonnegative wealth processes.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.3, unit cash, p. 653)][kardaras2012marketviability]. -/
lemma one_mem_wealthProcesses : (1 : (ℝ≥0 → Ω → ℝ)) ∈ M.wealthProcesses := by
  refine ⟨stronglyAdapted_const _ _, 1, fun _ _ => 0, M.cash_admissible zero_le_one, ?_⟩
  filter_upwards [M.integration.gain_const 0] with ω hω t
  simp [wealth, hω t]

/-- A deflator is itself locally a martingale, by applying its defining property to unit cash.

Source: [Kardaras, *Market viability via absence of arbitrage of the first kind*
(§2.3, p. 653)][kardaras2012marketviability]. -/
lemma IsEquivalentLocalMartingaleDeflator.locally_martingale {Z : (ℝ≥0 → Ω → ℝ)}
    (hZ : M.IsEquivalentLocalMartingaleDeflator Z) :
    Locally (fun Y => Martingale Y M.filtration M.measure) M.filtration Z M.measure := by
  simpa only [mul_one] using hZ.2.2 _ M.one_mem_wealthProcesses

end Market

end SemimartingaleMarket
