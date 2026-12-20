/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
public import Mathlib.Probability.ProbabilityMassFunction.Monad

@[expose] public section

/-! # Universal truthfulness and truthfulness in expectation

A randomized direct mechanism is a discrete probability distribution over deterministic direct
mechanisms with the same type domains and outcome space. Universal truthfulness checks each
mechanism in the support. Truthfulness in expectation compares the utility from truthful reporting
with that from a unilateral deviation, holding the agent's true type and the other reports fixed.
The expectations must be finite for both reports in the comparison. In the quasilinear case,
the outcome includes the payments and the utility subtracts the agent's payment from its valuation.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Definition 9.15 (deterministic incentive compatibility) and
  §9.5.6, Definition 9.38, pp. 231–232 (randomized mechanisms and both notions of truthfulness).
* J. D. Hartline and A. R. Karlin, "Profit maximization in mechanism design", *Algorithmic Game
  Theory*, Cambridge University Press, 2007, Definition 13.5 (truthfulness in expectation).
-/

namespace MathlibExt.GameTheory.MechanismDesign

variable {ι : Type*}

/-- A randomized direct mechanism samples a deterministic map from type reports to outcomes.
A single probability mass function is used for all report profiles. -/
abbrev RandomizedMechanism (Θ : ι → Type*) (O : Type*) := PMF ((∀ i, Θ i) → O)

namespace RandomizedMechanism

variable {Θ : ι → Type*} {O : Type*}

/-- A mechanism is universally truthful if each deterministic mechanism with positive probability
is dominant-strategy incentive compatible. -/
def IsUniversallyTruthful [DecidableEq ι] (m : RandomizedMechanism Θ O)
    (u : ∀ i, Θ i → O → ℝ) : Prop :=
  ∀ f ∈ m.support, IsDominantStrategyIncentiveCompatible u f

/-- The expected utility is `e` when the probability-weighted utilities have real sum `e`.
The agent's true type `t` determines its utility, which is evaluated at the outcome induced
by `reports`. A nonsummable family has no real expected utility in this sense. -/
def HasExpectedUtility (m : RandomizedMechanism Θ O) (u : ∀ i, Θ i → O → ℝ) (i : ι)
    (t : Θ i) (reports : ∀ j, Θ j) (e : ℝ) : Prop :=
  HasSum (fun f : (∀ j, Θ j) → O ↦ (m f).toReal * u i t (f reports)) e

/-- For every agent, true type, tuple of other reports, and alternative own report, both
expected utilities must exist as real numbers. Holding the agent's true type and the other
reports fixed, truth-telling must give at least the expected utility of the alternative. -/
def IsTruthfulInExpectation [DecidableEq ι] (m : RandomizedMechanism Θ O)
    (u : ∀ i, Θ i → O → ℝ) : Prop :=
  ∀ i (θ : ∀ j, Θ j) (t : Θ i), ∃ e₁ e₂ : ℝ,
    m.HasExpectedUtility u i (θ i) (Function.update θ i t) e₁ ∧
    m.HasExpectedUtility u i (θ i) θ e₂ ∧ e₁ ≤ e₂

/-- A point mass on a deterministic mechanism has that mechanism's utility as its expectation. -/
@[simp] theorem hasExpectedUtility_pure_iff (u : ∀ i, Θ i → O → ℝ) (f : (∀ j, Θ j) → O)
    (i : ι) (t : Θ i) (reports : ∀ j, Θ j) (e : ℝ) :
    HasExpectedUtility (PMF.pure f) u i t reports e ↔ e = u i t (f reports) := by
  classical
  have h : (fun g : (∀ j, Θ j) → O ↦ (PMF.pure f g).toReal * u i t (g reports)) =
      (fun g ↦ if g = f then u i t (f reports) else 0) := by
    funext g
    by_cases hgf : g = f
    · subst g
      simp
    · simp [hgf]
  rw [HasExpectedUtility, h]
  constructor
  · exact fun hs ↦ hs.unique (hasSum_ite_eq f _)
  · rintro rfl
    exact hasSum_ite_eq f _

/-- For a point mass on a deterministic mechanism, universal truthfulness is exactly
its dominant-strategy incentive compatibility. -/
@[simp] theorem isUniversallyTruthful_pure_iff [DecidableEq ι] (u : ∀ i, Θ i → O → ℝ)
    (f : (∀ j, Θ j) → O) :
    IsUniversallyTruthful (PMF.pure f) u ↔ IsDominantStrategyIncentiveCompatible u f := by
  simp [IsUniversallyTruthful]

/-- For a point mass on a deterministic mechanism, truthfulness in expectation is exactly
its dominant-strategy incentive compatibility. -/
@[simp] theorem isTruthfulInExpectation_pure_iff [DecidableEq ι] (u : ∀ i, Θ i → O → ℝ)
    (f : (∀ j, Θ j) → O) :
    IsTruthfulInExpectation (PMF.pure f) u ↔ IsDominantStrategyIncentiveCompatible u f := by
  simp [IsTruthfulInExpectation, IsDominantStrategyIncentiveCompatible]

end RandomizedMechanism

end MathlibExt.GameTheory.MechanismDesign
