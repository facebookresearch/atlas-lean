/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient
import Mathlib.Tactic

/-!
# The estimation-to-decisions meta-algorithm

In decision making with structured observations, a learner that could estimate the model would
still have to decide what to play. The estimation-to-decisions algorithm turns an estimate of the
model into a distribution over decisions: the one that plays the game of the
decision-estimation coefficient against that estimate.

* `EstimationOracle`: an oracle that reads the history of a run and outputs a model, the estimate
  of the round.
* `estimationError`: the Hellinger estimation error of a run, the total squared Hellinger
  distance between the true model and the estimates, averaged over the decisions of each round.
* `EstimationOracle.EstimatesIn`: the estimates lie in a given class of models.
* `HasEstimationBound`: the promise of an oracle, a bound on that error outside an event of
  probability at most $\delta$, whatever the learner.
* `IsE2DLearner`: a learner whose distribution of each round is a near-minimizer, up to a slack
  $\eta$, of the game of the decision-estimation coefficient against the estimate of that round.
* `IsE2DLearner.integral_le`: the bound of one round, the instantaneous regret of such a learner
  at most the coefficient relative to the estimate, plus the slack, plus $\gamma$ times the mean
  squared Hellinger distance to the estimate.

**Reading.** The algorithm never needs the true model: it plays against its own estimate, and the
bound of one round turns the quality of that estimate into regret.

## Conventions

Rounds are numbered from $0$; the estimate of round $t$ reads the first $t$ rounds of the history.
The squared Hellinger distance of the source is twice the square of the Hellinger distance of the
library. The expectations are Bochner integrals, which are $0$ when the function is not integrable,
and the measure of a non-measurable set is its outer measure; the promise of an oracle bounds the
measure of the histories where the error is too large, so it needs no measurability of the estimates
in the history.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Definition 7.1 and Algorithm 7.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open scoped ENNReal

namespace Cslib.MachineLearning.DecisionMaking

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **Online estimation oracle.** In decision making with structured observations, an online
estimation oracle reads, before each round, the decisions, rewards and observations of the rounds
already played, and outputs a model: its estimate of the model that generates the data. The
estimate need not lie in the class of the learner.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Definition 7.1, in substance. -/
structure EstimationOracle (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The estimate after a history of the rounds already played. -/
  estimate (t : ℕ) : History D O t → Model D O

/-- **Hellinger estimation error of a run.** Let $M^\star$ be a model, $p$ a learner, $\hat M$ an
online estimation oracle and $T$ a number of rounds. On a history of $T$ rounds, the Hellinger
estimation error is

$$
\mathrm{Est}_H = \sum_{t < T} \mathbb E_{\pi \sim p_t}
  \big[D_H^2\big(M^\star(\pi), \hat M_t(\pi)\big)\big] ,
$$

where $p_t$ is the distribution the learner draws the decision of round $t$ from, after the first
$t$ rounds of the history, $\hat M_t$ is the estimate after those rounds, and
$D_H^2 = 2 d_{\mathrm{Hell}}^2$ is the squared Hellinger distance of the source. It is a function
of the history, so a random quantity of the run.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Definition 7.1, in
substance. -/
noncomputable def estimationError (Mstar : Model D O) (p : Learner D O)
    (oracle : EstimationOracle D O) (T : ℕ) (h : History D O T) : ℝ :=
  ∑ t : Fin T, ∫ π, 2 * hellingerDist (Mstar.kernel π)
      ((oracle.estimate t fun i ↦ h (Fin.castLE t.isLt.le i)).kernel π) ^ 2
    ∂(p.kernel t fun i ↦ h (Fin.castLE t.isLt.le i))

/-- **Estimates in a class of models.** An online estimation oracle has its estimates in a class
$\widehat{\mathcal M}$ of models when, after every history, its estimate is a member of
$\widehat{\mathcal M}$. The class may be larger than the class of the learner.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Definition 7.1, in substance. -/
def EstimationOracle.EstimatesIn (oracle : EstimationOracle D O) (𝓜' : Set (Model D O)) : Prop :=
  ∀ (t : ℕ) (h : History D O t), oracle.estimate t h ∈ 𝓜'

/-- **The promise of an estimation oracle.** Let $\mathcal M$ be a class of models, $\hat M$ an
online estimation oracle, $T$ a number of rounds and $\delta$ and $B$ real numbers. The oracle has
estimation bound $B$ at confidence $\delta$ when, for every model $M^\star$ of the class and every
learner, the law of the history of $T$ rounds gives measure at most $\delta$ to the histories whose
Hellinger estimation error exceeds $B$. That measure is an outer measure when this set of histories
is not measurable, so in every case the error is at most $B$ outside an event of probability at
most $\delta$. The bound does not depend on the history or on the learner, as the source requires:
producing history-dependent estimates is not by itself enough.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Definition 7.1, in
substance. -/
def HasEstimationBound (𝓜 : Set (Model D O)) (oracle : EstimationOracle D O) (T : ℕ)
    (δ B : ℝ) : Prop :=
  ∀ Mstar ∈ 𝓜, ∀ p : Learner D O,
    historyLaw Mstar p T {h | B < estimationError Mstar p oracle T h} ≤ ENNReal.ofReal δ

/-- **Estimation-to-decisions learner.** Let $\gamma$ and $\eta$ be real numbers, $\mathcal M$ a
class of models and $\hat M$ an online estimation oracle. A learner follows estimation to
decisions with scale $\gamma$ and slack $\eta$ when, after every history, the distribution it
draws the next decision from makes the payoff of the game of the decision-estimation coefficient
against the current estimate at most $\mathrm{dec}_\gamma(\mathcal M, \hat M_t) + \eta$ for every
model of the class: that is, for every $M \in \mathcal M$,

$$
\mathbb E_{\pi \sim p_t}\Big[\sup_{\pi'} f^M(\pi') - f^M(\pi) -
  \gamma D_H^2\big(M(\pi), \hat M_t(\pi)\big)\Big] \le
  \mathrm{dec}_\gamma(\mathcal M, \hat M_t) + \eta .
$$

With $\eta = 0$ the distribution attains the infimum of the coefficient, the arg min of the source;
a positive slack allows for an infimum that is not attained. As in the coefficient, the supremum
over $\pi'$ is that of real numbers, $0$ for values unbounded above, and the expectation is $0$ when
the payoff is not integrable; for models with bounded means the first case does not occur.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, Algorithm 7.1, in substance,
which takes the arg min. -/
def IsE2DLearner (γ : ℝ) (𝓜 : Set (Model D O)) (oracle : EstimationOracle D O) (η : ℝ)
    (p : Learner D O) : Prop :=
  ∀ (t : ℕ) (h : History D O t), ∀ M ∈ 𝓜,
    ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π -
        γ * (2 * hellingerDist (M.kernel π) ((oracle.estimate t h).kernel π) ^ 2))
      ∂(p.kernel t h) ≤ decRef γ 𝓜 (oracle.estimate t h) + η

/-- **A larger slack is a weaker requirement.** A learner that follows estimation to decisions
with scale $\gamma$ and slack $\eta$ follows it with every slack $\eta' \ge \eta$.

Source: derived here. -/
theorem IsE2DLearner.mono_slack {γ : ℝ} {𝓜 : Set (Model D O)} {oracle : EstimationOracle D O}
    {η η' : ℝ} {p : Learner D O} (hp : IsE2DLearner γ 𝓜 oracle η p) (hη : η ≤ η') :
    IsE2DLearner γ 𝓜 oracle η' p := fun t h M hM ↦
  (hp t h M hM).trans (by linarith)

-- The squared Hellinger distance to the estimate is integrable against a finite measure, when
-- the decisions are countable or the reward-observation space is countably generated.
private theorem integrable_hellinger [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)]
    (M M' : Model D O) (p : Measure D) [IsFiniteMeasure p] :
    Integrable (fun π ↦ 2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2) p := by
  refine Integrable.of_mem_Icc 0 2 ((measurable_const.mul
    ((measurable_hellingerDist_kernel M.kernel M'.kernel).pow_const 2)).aemeasurable)
    (Filter.Eventually.of_forall fun π ↦ ?_)
  have h0 := hellingerDist_nonneg (M.kernel π) (M'.kernel π)
  have h1 := hellingerDist_le_one (M.kernel π) (M'.kernel π)
  exact ⟨by positivity, by nlinarith⟩

/-- **The bound of one round.** Let $\gamma$ be a real number, $\mathcal M$ a class of models,
$\hat M$ an online estimation oracle and $p$ a learner that follows estimation to decisions with
scale $\gamma$ and slack $\eta$. Let $M^\star$ be a model of the class with bounded means, and let
the decisions be countable or the space of rewards and observations countably generated. Then
after every history the instantaneous regret of the learner under $M^\star$ obeys

$$
\mathbb E_{\pi \sim p_t}\big[\sup_{\pi'} f^{M^\star}(\pi') - f^{M^\star}(\pi)\big] \le
  \mathrm{dec}_\gamma(\mathcal M, \hat M_t) + \eta +
  \gamma\, \mathbb E_{\pi \sim p_t}\big[D_H^2\big(M^\star(\pi), \hat M_t(\pi)\big)\big] ,
$$

the regret of the round against the coefficient relative to the estimate, the slack, and
$\gamma$ times the estimation error of the round.

Source: D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive
decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4, the first step of the proof of
Theorem 7.1, in substance. -/
theorem IsE2DLearner.integral_le [MeasurableSpace.CountableOrCountablyGenerated D (ℝ × O)]
    {γ : ℝ} {𝓜 : Set (Model D O)} {oracle : EstimationOracle D O} {η : ℝ} {p : Learner D O}
    (hp : IsE2DLearner γ 𝓜 oracle η p) {Mstar : Model D O} (hMstar : Mstar ∈ 𝓜)
    (hbdd : Mstar.HasBoundedMeans) (t : ℕ) (h : History D O t) :
    ∫ π, ((⨆ π', Mstar.meanReward π') - Mstar.meanReward π) ∂(p.kernel t h) ≤
      decRef γ 𝓜 (oracle.estimate t h) + η +
        γ * ∫ π, 2 * hellingerDist (Mstar.kernel π) ((oracle.estimate t h).kernel π) ^ 2
          ∂(p.kernel t h) := by
  have hpay := integrable_payoff hbdd (oracle.estimate t h) γ (p.kernel t h)
  have hhell := integrable_hellinger Mstar (oracle.estimate t h) (p.kernel t h)
  have hgap : Integrable (fun π ↦ (⨆ π', Mstar.meanReward π') - Mstar.meanReward π)
      (p.kernel t h) := by
    have hsum := hpay.add (hhell.const_mul γ)
    refine hsum.congr (Filter.Eventually.of_forall fun π ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hsplit := integral_sub hgap (hhell.const_mul γ)
  have hkey := hp t h Mstar hMstar
  have hcongr : ∫ π, ((⨆ π', Mstar.meanReward π') - Mstar.meanReward π -
      γ * (2 * hellingerDist (Mstar.kernel π) ((oracle.estimate t h).kernel π) ^ 2))
      ∂(p.kernel t h) =
      (∫ π, ((⨆ π', Mstar.meanReward π') - Mstar.meanReward π) ∂(p.kernel t h)) -
        ∫ π, γ * (2 * hellingerDist (Mstar.kernel π) ((oracle.estimate t h).kernel π) ^ 2)
          ∂(p.kernel t h) := hsplit
  rw [hcongr, integral_const_mul] at hkey
  linarith

end Cslib.MachineLearning.DecisionMaking
