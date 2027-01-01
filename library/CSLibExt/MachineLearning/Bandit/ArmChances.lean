/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.BretagnolleHuber

/-!
# Chances of the arms, round by round

How do expected numbers of pulls, and the comparison of two bandits, reduce to one round? The
expected number of pulls of an arm is the sum over the rounds of the expected chances that the
policy pulls it, and in each round the chances of complementary sets of arms under two bandits add
up to at least $\frac12 \exp(-D_t)$.

**Setting.** A stochastic bandit with $k$ arms and a policy, which chooses the arm of round $t + 1$
from the arms and rewards of the first $t$ rounds, possibly at random; the laws are those of the
canonical model of `CanonicalModel`.

* `integral_pullCount_eq_sum_chances`: the expected number of pulls of an arm in $n$ rounds is the
  sum over the rounds $t < n$ of the expected chance that the policy pulls it in round $t + 1$.
* `chance_add_chance_compl_ge`: for two bandits, a round $t$ and a set $A$ of arms, the expected
  chance of $A$ in round $t + 1$ under the first bandit plus that of the complement of $A$ under the
  second is at least $\frac12 \exp(-D_t)$, where $D_t$ is the relative entropy of the laws of the
  first $t$ rounds.

**Reading.** The two statements are the round-by-round steps of lower bounds that compare two
bandits.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, Journal of the ACM
  64(5) (2017).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **For every bandit with $k$ arms, every policy, every horizon $n$ and every arm $i$, the
expected number of pulls of $i$ in the first $n$ rounds is the sum over the rounds $t < n$ of the
expected chance that the policy pulls $i$ in round $t + 1$.** Let $\nu$ be a stochastic bandit with
$k$ arms and $\pi$ a policy, which chooses the arm of round $t + 1$ from the arms and rewards of the
first $t$ rounds, possibly at random, with law $\pi_t(\cdot \mid H_t)$ given the history $H_t$ of
the first $t$ rounds. Then for every $n$ and every arm $i$,
$$E[T_i(n)] = \sum_{t < n} E[\pi_t(\{i\} \mid H_t)],$$
where $T_i(n)$ is the number of pulls of $i$ in the first $n$ rounds, the expectation in the term of
round $t$ is under the law of the first $t$ rounds, and the sum is taken in $[0, \infty]$ and then
read as a real number.

Source: the form for the real integral of the count of an equality in $[0, \infty]$,
`lintegral_pullCount_eq_sum_policy_singleton`, with the standard conversion for a nonnegative
function; in substance S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
Journal of the ACM 64(5) (2017), Section 2.1, equation (2), where the expected number of plays of an
arm is the sum over the rounds of the chances that it is played. -/
theorem integral_pullCount_eq_sum_chances (ν : StochasticBandit k) (π : Policy k) (n : ℕ)
    (i : Fin k) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n =
      (∑ t : Fin n, ∫⁻ h, π.kernel t h {i} ∂canonicalLaw ν π t).toReal := by
  -- The count is a nonnegative measurable function: its integral is that of its `ℝ≥0∞` value.
  have hm : Measurable fun h : History k n ↦ (pullCount i h : ℝ) :=
    (measurable_of_countable _).comp (measurable_pullCount i)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hm.aestronglyMeasurable, ← lintegral_pullCount_eq_sum_policy_singleton]
  congr 1
  exact lintegral_congr fun h ↦ ENNReal.ofReal_natCast _

/-- **For two bandits with $k$ arms, a policy, a round $t$ and a set $A$ of arms, the expected
chance that the policy plays an arm of $A$ in round $t + 1$ under the first bandit, plus the
expected chance that it plays an arm outside $A$ under the second, is at least $\frac12 \exp(-D_t)$,
where $D_t$ is the relative entropy of the laws of the first $t$ rounds.** Let $\nu$ and $\nu'$ be
stochastic bandits with $k$ arms, $\pi$ a policy, $t$ a number of rounds and $A$ a set of arms.
Write $P_t$ and $P'_t$ for the laws of the first $t$ rounds under $\nu$ and under $\nu'$ with the
policy $\pi$, and $\pi_t(\cdot \mid H_t)$ for the law of the arm of round $t + 1$ given the history
$H_t$ of the first $t$ rounds. Then
$$\frac12 \exp\big(-D(P_t \,\|\, P'_t)\big) \le E_{P_t}[\pi_t(A \mid H_t)] +
E_{P'_t}[\pi_t(A^c \mid H_t)],$$
with $\exp(-\infty) = 0$, both sides being in $[0, \infty]$. When the relative entropy is infinite
the left side is $0$. At $t = 0$ both laws are the point mass at the empty history and the relative
entropy is $0$, so that the left side is $1/2$.

Source: the Bretagnolle–Huber inequality, as in T. Lattimore and Cs. Szepesvári, *Bandit
Algorithms*, Cambridge University Press, 2020, Theorem 14.2, applied to the laws of the first $t$
rounds followed by the arm of round $t + 1$, whose relative entropy is that of the laws of the first
$t$ rounds. Written here in this form, for the expected chances under a common policy. -/
theorem chance_add_chance_compl_ge (ν ν' : StochasticBandit k) (π : Policy k) (t : ℕ)
    (A : Set (Fin k)) :
    2⁻¹ * EReal.exp (-(klDiv (canonicalLaw ν π t) (canonicalLaw ν' π t) : EReal)) ≤
      ∫⁻ h, π.kernel t h A ∂canonicalLaw ν π t + ∫⁻ h, π.kernel t h Aᶜ ∂canonicalLaw ν' π t := by
  -- The event that the arm of round `t + 1` is in `A`, on histories of `t` rounds and an arm.
  set E : Set (History k t × Fin k) := {p | p.2 ∈ A} with hE
  have hEm : MeasurableSet E := measurable_snd (Set.toFinite A).measurableSet
  -- Each expected chance is the measure of `E` or of its complement under the law of the first
  -- `t` rounds followed by the arm of round `t + 1`.
  have h1 : ∫⁻ h, π.kernel t h A ∂canonicalLaw ν π t = (canonicalLaw ν π t ⊗ₘ π.kernel t) E := by
    rw [Measure.compProd_apply hEm]
    rfl
  have h2 : ∫⁻ h, π.kernel t h Aᶜ ∂canonicalLaw ν' π t =
      (canonicalLaw ν' π t ⊗ₘ π.kernel t) Eᶜ := by
    rw [Measure.compProd_apply hEm.compl]
    rfl
  -- The common kernel of the arm does not change the relative entropy.
  rw [h1, h2, ← klDiv_compProd_left (canonicalLaw ν π t) (canonicalLaw ν' π t) (π.kernel t)]
  exact inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl _ _ hEm

end Cslib.MachineLearning.Bandit
