/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import CSLibExt.MachineLearning.Bandit.OffPolicyEvaluation
public import MathlibExt.Probability.Statistics.EstimationRisk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unbiased estimates from one logged action are importance weighting plus a control variate

A behavior law $\mu$ on a finite set of actions picks an action $a$, and its reward $r(a)$ is seen.
An estimator $g$ turns the action and its reward into a number; it may use both $\mu$ and a target
law $\pi$, which it knows. It is unbiased for every reward function when, for every $r$, its mean
$\sum_a \mu(a)\, g(a, r(a))$ equals the target's mean reward $\sum_a \pi(a)\, r(a)$. On the actions
that the behavior plays, these estimators are exactly the importance weight $\pi(a) x / \mu(a)$ plus
a function $c$ of the action whose mean $\sum_a \mu(a) c(a)$ is $0$, and they exist only when the
behavior covers the target: $\pi(a) = 0$ wherever $\mu(a) = 0$. So no estimator is unbiased for
every reward function as soon as the target plays an action that the behavior never plays.

**Setting.** The actions form a finite type and $\mu$, $\pi$ are real weights; for probability
laws the sums are means. Off the actions with $\mu(a) = 0$ the estimator is never used, and
nothing is required of it there.

* `IsUnbiased`: unbiased for every reward function.
* `importanceWeighting`: the importance weight times the reward, and $0$ where $\mu(a) = 0$; it is
  the estimate of `OffPolicyEvaluation` for one logged action.
* `isUnbiased_iff`: the unbiased estimators are importance weighting plus a control variate of
  mean $0$, under coverage.
* `not_isUnbiased`: without coverage, no estimator is unbiased for every reward function.
* `isUnbiased_importanceWeighting_iff`: importance weighting is unbiased for every reward function
  exactly under coverage.
* `logLaw`, `isUnbiased_iff_estimationRisk`: for nonnegative weights of total $1$, unbiased for
  every reward function is unbiasedness in the sense of `EstimationRisk.IsUnbiased` for the laws of
  the logged pair $(a, r(a))$, one for each reward function $r$.

## References

* D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite
  universe*, Journal of the American Statistical Association 47 (1952).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.UnbiasedOffPolicyEstimates

open Finset

variable {A : Type*} [Fintype A]

/-- **Unbiased for every reward function.** For real weights $\mu$ (the behavior) and $\pi$ (the
target) on a finite set of actions, an estimator $g$, which maps an action $a$ and its reward $x$ to
a number, is unbiased for every reward function when
$\sum_a \mu(a)\, g(a, r(a)) = \sum_a \pi(a)\, r(a)$ for every reward function $r$. For
probability laws the two sides are the mean of the estimate from one logged action and the target's
mean reward.

Source: introduced here as notation. -/
def IsUnbiased (μ π : A → ℝ) (g : A → ℝ → ℝ) : Prop :=
  ∀ r : A → ℝ, ∑ a, μ a * g a (r a) = ∑ a, π a * r a

/-- **Importance weighting: the reward times $\pi(a)/\mu(a)$, and $0$ where $\mu(a) = 0$.** For real
weights $\mu$ and $\pi$ on a finite set of actions, an action $a$ and a reward $x$, the estimate
$\pi(a) x / \mu(a)$ when $\mu(a) \ne 0$ and $0$ otherwise: the importance-weighting estimate of
off-policy evaluation from $n$ logged actions, for $n = 1$.

Source: the estimator of D. G. Horvitz and D. J. Thompson, *A generalization of sampling without
replacement from a finite universe*, Journal of the American Statistical Association 47 (1952);
introduced here as notation, for the case $n = 1$ of the estimate from $n$ logged actions. -/
noncomputable def importanceWeighting (μ π : A → ℝ) (a : A) (x : ℝ) : ℝ :=
  OffPolicyEvaluation.importanceWeighting μ π ![a] ![x]

omit [Fintype A] in
-- The estimate is the ratio of the weights times the reward, which is `0` where `μ a = 0`.
private theorem importanceWeighting_eq (μ π : A → ℝ) (a : A) (x : ℝ) :
    importanceWeighting μ π a x = π a / μ a * x := by
  simp [importanceWeighting, OffPolicyEvaluation.importanceWeighting]

-- Changing the reward of one action changes the logged sum by the weighted change there.
private theorem sum_update [DecidableEq A] (w : A → ℝ) (f : A → ℝ → ℝ) (b : A) (x : ℝ) :
    ∑ a, w a * f a (Function.update (0 : A → ℝ) b x a) =
      ∑ a, w a * f a 0 + w b * (f b x - f b 0) := by
  have h : ∑ a, w a * f a (Function.update (0 : A → ℝ) b x a) - ∑ a, w a * f a 0 =
      w b * (f b x - f b 0) := by
    rw [← sum_sub_distrib, sum_eq_single b]
    · simp [mul_sub]
    · intro a _ hab
      simp [Function.update_of_ne hab]
    · simp
  linarith

/-- **An estimator from one logged action is unbiased for every reward function exactly when the
behavior covers the target and, on the actions that the behavior plays, the estimator is importance
weighting plus a control variate of mean $0$.** For real weights $\mu$ and $\pi$ on a finite set of
actions and an estimator $g$, $g$ is unbiased for every reward function if and only if $\pi(a) = 0$
wherever $\mu(a) = 0$ and some $c$ with $\sum_a \mu(a) c(a) = 0$ gives
$g(a, x) = \pi(a) x / \mu(a) + c(a)$ for every action $a$ with $\mu(a) \ne 0$ and every reward $x$.

Source: derived here. -/
theorem isUnbiased_iff {μ π : A → ℝ} {g : A → ℝ → ℝ} :
    IsUnbiased μ π g ↔ (∀ a, μ a = 0 → π a = 0) ∧
      ∃ c : A → ℝ, ∑ a, μ a * c a = 0 ∧ ∀ a, μ a ≠ 0 → ∀ x, g a x = π a * x / μ a + c a := by
  classical
  constructor
  · intro h
    have h0 : ∑ a, μ a * g a 0 = 0 := by simpa using h 0
    -- the change of the estimate at one action pays exactly the target's weight there
    have h1 : ∀ b x, μ b * (g b x - g b 0) = π b * x := by
      intro b x
      have := h (Function.update 0 b x)
      rw [sum_update, h0, zero_add] at this
      rw [this, sum_eq_single b (fun a _ hab => by simp [Function.update_of_ne hab]) (by simp)]
      simp
    refine ⟨fun b hb => by simpa [hb] using (h1 b 1).symm, fun a => g a 0, h0, fun a ha x => ?_⟩
    have := h1 a x
    field_simp
    linarith
  · rintro ⟨hcov, c, hc, hg⟩ r
    have hterm : ∀ a, μ a * g a (r a) = π a * r a + μ a * c a := by
      intro a
      by_cases ha : μ a = 0
      · simp [ha, hcov a ha]
      · rw [hg a ha]
        field_simp
    simp only [hterm, sum_add_distrib, hc, add_zero]

/-- **No estimator is unbiased for every reward function as soon as the target plays an action that
the behavior never plays.** For real weights $\mu$ and $\pi$ on a finite set of actions and an
action $a$ with $\mu(a) = 0$ and $\pi(a) \ne 0$, no estimator $g$ is unbiased for every reward
function.

Source: derived here. -/
theorem not_isUnbiased {μ π : A → ℝ} {a : A} (hμ : μ a = 0) (hπ : π a ≠ 0) (g : A → ℝ → ℝ) :
    ¬ IsUnbiased μ π g := fun h => hπ ((isUnbiased_iff.1 h).1 a hμ)

/-- **Importance weighting is unbiased for every reward function exactly when the behavior covers
the target.** For real weights $\mu$ and $\pi$ on a finite set of actions, importance weighting is
unbiased for every reward function if and only if $\pi(a) = 0$ wherever $\mu(a) = 0$.

Source: in substance, D. G. Horvitz and D. J. Thompson, *A generalization of sampling without
replacement from a finite universe*, Journal of the American Statistical Association 47 (1952).
Derived here: this statement. -/
theorem isUnbiased_importanceWeighting_iff {μ π : A → ℝ} :
    IsUnbiased μ π (importanceWeighting μ π) ↔ ∀ a, μ a = 0 → π a = 0 := by
  refine ⟨fun h => (isUnbiased_iff.1 h).1, fun h => isUnbiased_iff.2 ⟨h, 0, by simp,
    fun a ha x => ?_⟩⟩
  rw [importanceWeighting_eq, Pi.zero_apply, add_zero, div_mul_eq_mul_div]

section EstimationRisk

open MeasureTheory

/-- **The law of the logged pair: an action drawn from $\mu$ with its reward $r(a)$.** For
nonnegative weights $\mu$ of total $1$ on a finite set of actions and a reward function $r$, the
probability measure on pairs of an action and a real number that gives the pair $(a, r(a))$ the mass
$\mu(a)$.

Source: introduced here as notation. -/
noncomputable def logLaw [MeasurableSpace A] {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (r : A → ℝ) : ProbabilityMeasure (A × ℝ) :=
  ⟨∑ a, ENNReal.ofReal (μ a) • Measure.dirac (a, r a), ⟨by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hμ0 a, hμ1, ENNReal.ofReal_one]⟩⟩

-- The estimate is integrable under the law of the logged pair, with the logged sum as mean.
private theorem integrable_integral [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) (g : A → ℝ → ℝ) (r : A → ℝ) :
    Integrable (fun p : A × ℝ => g p.1 p.2) (logLaw hμ0 hμ1 r : Measure (A × ℝ)) ∧
      ∫ p, g p.1 p.2 ∂(logLaw hμ0 hμ1 r : Measure (A × ℝ)) = ∑ a, μ a * g a (r a) := by
  have hi : ∀ a ∈ (univ : Finset A), Integrable (fun p : A × ℝ => g p.1 p.2)
      (ENNReal.ofReal (μ a) • Measure.dirac (a, r a)) :=
    fun a _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.2 hi, ?_⟩
  change ∫ p, g p.1 p.2 ∂(∑ a, ENNReal.ofReal (μ a) • Measure.dirac (a, r a)) = _
  rw [integral_finsetSum_measure hi]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hμ0 a), smul_eq_mul]

/-- **For nonnegative weights $\mu$ of total $1$, an estimator is unbiased for every reward function
exactly when, for every reward function $r$, its value at the logged pair is integrable with the
target's mean reward as mean.** For nonnegative weights $\mu$ with $\sum_a \mu(a) = 1$, real
weights $\pi$ and an estimator $g$, the estimator is unbiased for every reward function if and only
if, for every $r$, the estimate $g(a, x)$ of a pair $(a, x)$ drawn from the law of the logged pair
is integrable with mean $\sum_a \pi(a) r(a)$. This is the usual notion of an unbiased estimator for
a family of probability measures, here the laws of the logged pair over all reward functions.

Source: derived here. -/
theorem isUnbiased_iff_estimationRisk [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ π : A → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : ∑ a, μ a = 1) (g : A → ℝ → ℝ) :
    IsUnbiased μ π g ↔ MathlibExt.Probability.Statistics.EstimationRisk.IsUnbiased
      (fun p : A × ℝ => g p.1 p.2) (logLaw hμ0 hμ1) (fun r => ∑ a, π a * r a) := by
  unfold IsUnbiased MathlibExt.Probability.Statistics.EstimationRisk.IsUnbiased
  refine forall_congr' fun r => ?_
  obtain ⟨hint, heq⟩ := integrable_integral hμ0 hμ1 g r
  rw [heq]
  exact ⟨fun h => ⟨hint, h⟩, fun h => h.2⟩

end EstimationRisk

end Cslib.MachineLearning.Bandit.UnbiasedOffPolicyEstimates
