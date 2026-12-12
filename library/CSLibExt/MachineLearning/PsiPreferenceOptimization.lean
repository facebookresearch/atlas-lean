/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedReward

/-!
# Ψ-preference optimization

Let `X` and `Y` be finite types of contexts and actions, `ρ` a probability mass function on `X`,
`μ` a behaviour policy, `p x y y' ∈ [0, 1]` the probability that a rater prefers `y` to `y'`
given `x`, `πref` a reference policy and `τ > 0`. For `Ψ : ℝ → ℝ`, the Ψ-preference
optimization (ΨPO) objective of a policy `π` is

`E_{x ∼ ρ, y ∼ π(· | x), y' ∼ μ(· | x)} Ψ (p x y y') - τ E_{x ∼ ρ} KL (π(· | x) ‖ πref(· | x))`,

with `y` and `y'` drawn independently. It is the KL-regularized reward objective
`Cslib.MachineLearning.KLRegularizedReward.objective` of the reward
`g (x, y) = E_{y' ∼ μ(· | x)} Ψ (p x y y')` with `β = τ`, which is how `objective` below is
defined.

## Main results

* `transformedPreference`: the reward `g (x, y) = ∑ y', μ(y' | x) * Ψ (p x y y')`.
* `totalPreference`: `p (y ≻ μ | x) = ∑ y', μ(y' | x) * p x y y'`, the transformed preference
  for `Ψ` the identity.
* `objective`: the ΨPO objective, as the KL-regularized reward objective of
  `transformedPreference`.
* `objective_eq`: it is `∑ x, ρ(x) * (∑ y, π(y | x) * g (x, y) - τ * KL(π(· | x) ‖ πref(· | x)))`.
* `transformedPreference_id`, `objective_id`: for `Ψ` the identity the reward is the total
  preference `p (y ≻ μ | x)`, so the objective is the identity-preference optimization (IPO)
  objective, the `ρ`-expected total preference of `π` over `μ` minus the KL penalty.

The source takes `Ψ` non-decreasing and `p` with values in `[0, 1]`; neither is needed for the
objective to be defined or for the results here, so neither is assumed.

## References

* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos,
  *A General Theoretical Paradigm to Understand Learning from Human Preferences*, Proceedings
  of the 27th International Conference on Artificial Intelligence and Statistics
  (AISTATS 2024), PMLR 238: Section 2 for the notation and the total preference, Section 4,
  equation (6), for the ΨPO objective, Section 5.1 for the reward `g`, and Section 5,
  equation (8), for the identity-preference case.
-/

@[expose] public section

namespace Cslib.MachineLearning.PsiPreferenceOptimization

open MeasureTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Transformed preference against the behaviour policy.** For a behaviour policy `μ`, a
preference probability `p` and a transform `Ψ`, the transformed preference of the action `y` at
the context `x` is `∑_{y'} μ(y' | x) Ψ(p(y ≻ y' | x))`, the expectation of `Ψ` applied to the
preference of `y` over an action drawn from `μ(· | x)`.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 4, equation (6), where this expectation is the inner one of
the objective, and Section 5.1, where the source names it `g`. -/
noncomputable def transformedPreference (Ψ : ℝ → ℝ) (p : X → Y → Y → ℝ) (μ : X → PMF Y)
    (q : X × Y) : ℝ :=
  ∑ y', (μ q.1 y').toReal * Ψ (p q.1 q.2 y')

/-- **Total preference against the behaviour policy.** For a behaviour policy `μ` and a
preference probability `p`, the total preference of the action `y` at the context `x` is
`p(y ≻ μ | x) = ∑_{y'} μ(y' | x) p(y ≻ y' | x)`.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 2. -/
noncomputable def totalPreference (p : X → Y → Y → ℝ) (μ : X → PMF Y) (q : X × Y) : ℝ :=
  ∑ y', (μ q.1 y').toReal * p q.1 q.2 y'

/-- **The Ψ-preference optimization objective.** For finite contexts and actions, a context law
`ρ`, a transform `Ψ`, a preference probability `p`, a behaviour policy `μ`, a reference policy
`πref` and a real `τ`, the ΨPO objective of a policy `π` is the KL-regularized reward objective
with coefficient `τ` of the reward `transformedPreference Ψ p μ`: the expected transformed
preference of an action drawn from `π` over an independent action drawn from `μ`, minus `τ`
times the `ρ`-expected Kullback–Leibler divergence of `π` from `πref`.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 4, equation (6). -/
noncomputable def objective [Fintype X] (ρ : PMF X) (Ψ : ℝ → ℝ) (p : X → Y → Y → ℝ)
    (μ πref : X → PMF Y) (τ : ℝ) (π : X → PMF Y) : EReal :=
  KLRegularizedReward.objective ρ (transformedPreference Ψ p μ) πref τ π

/-- **The ΨPO objective in terms of its two parts.** The objective is the `ρ`-average over
contexts of the expected transformed preference of an action drawn from `π(· | x)` minus `τ`
times the Kullback–Leibler divergence of `π(· | x)` from `πref(· | x)`.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 4, equation (6). -/
theorem objective_eq [Fintype X] (ρ : PMF X) (Ψ : ℝ → ℝ) (p : X → Y → Y → ℝ)
    (μ πref : X → PMF Y) (τ : ℝ) (π : X → PMF Y) :
    objective ρ Ψ p μ πref τ π =
      ∑ x, ((ρ x).toReal : EReal) *
        (((∑ y, (π x y).toReal * ∑ y', (μ x y').toReal * Ψ (p x y y') : ℝ) : EReal) -
          (τ : EReal) * (klDiv (π x).toMeasure (πref x).toMeasure : EReal)) :=
  rfl

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **The identity transform gives the total preference.** For `Ψ` the identity the transformed
preference of an action is its total preference `p(y ≻ μ | x)` against the behaviour policy.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 5, equation (8). -/
theorem transformedPreference_id (p : X → Y → Y → ℝ) (μ : X → PMF Y) :
    transformedPreference id p μ = totalPreference p μ := rfl

/-- **The identity-preference optimization objective.** For `Ψ` the identity the ΨPO objective
is the `ρ`-expected total preference of `π` over the behaviour policy `μ`, minus `τ` times the
`ρ`-expected Kullback–Leibler divergence of `π` from `πref`: the IPO objective.

Source: M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, PMLR 238, Section 5, equation (8). -/
theorem objective_id [Fintype X] (ρ : PMF X) (p : X → Y → Y → ℝ) (μ πref : X → PMF Y) (τ : ℝ)
    (π : X → PMF Y) :
    objective ρ id p μ πref τ π =
      KLRegularizedReward.objective ρ (totalPreference p μ) πref τ π := rfl

end Cslib.MachineLearning.PsiPreferenceOptimization
