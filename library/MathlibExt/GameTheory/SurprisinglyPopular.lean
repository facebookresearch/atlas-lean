/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.CommonPrior
import Mathlib.Tactic

/-!
# The surprisingly popular answer of a panel of respondents

Respondents, for example several language models, answer a yes/no question from their own
evidence, and each also predicts how often the others give each answer. There are two worlds of
positive prior probability and two answers, and every respondent's evidence is the answer
$\mathsf{true}$ with probability $\alpha$ in the world $\mathsf{true}$ and $\beta$ in the world
$\mathsf{false}$, $0 < \beta < \alpha < 1$. Every respondent reports its own evidence as its answer
and predicts the shares of the answers by Bayes' rule from the common prior and its own evidence.
Which answer should be believed when the majority can be wrong?

* `meanPrediction`: the average, over the respondents of a world, of their predicted share of an
  answer, in the common-prior signal model of peer prediction.
* `lik_false_lt_peerPosterior_lt`: for $\beta < \alpha$, every respondent predicts a share of the
  answer $\mathsf{true}$ strictly between $\beta$ and $\alpha$.
* `meanPrediction_lt_lik_iff`: for $\beta < \alpha$, an answer has an actual share above its
  average prediction exactly in its own world.
* `majority_iff`: the majority is right in the world $\mathsf{true}$ exactly when $\alpha > 1/2$,
  and in the world $\mathsf{false}$ exactly when $\beta < 1/2$.

**Reading.** When every respondent reports its own evidence and predicts by Bayes' rule, for every
prior with positive probabilities and every $\beta < \alpha$, the rule that believes the answer
whose actual share exceeds its average predicted share picks the true world in both worlds, while
the majority is right in the world $\mathsf{true}$ only when $\alpha > 1/2$. With
the prior $1/2$, $\alpha = 7/20$ and $\beta = 1/10$, as for the question of the authors named below
whether Philadelphia is the capital of Pennsylvania, with $\mathsf{true}$ for "no" and numbers
chosen here, $13/20$ of the respondents give the wrong answer, yet "no" is given by $7/20$ of them
against an average prediction of $659/2790$. The shares here are the probabilities of the answers,
the limit of many respondents.

Nothing is claimed for finite panels, for more than two worlds or answers, or for respondents who
do not share the prior, do not report their evidence or predict in another way.

## References

* D. Prelec, H. S. Seung and J. McCoy, *A solution to the single-question crowd wisdom problem*,
  Nature 541 (2017).
* D. Prelec, *A Bayesian truth serum for subjective data*, Science 306 (2004).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SurprisinglyPopular

open MathlibExt.GameTheory.PeerPrediction

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

/-- **The average, over the respondents of a world, of their predicted share of an answer.** For a
common-prior signal model with states $\omega$, answers $s$, likelihoods $\ell_\omega(s)$ and Bayes
predictions $q_s(s')$ of the share of the answer $s'$ by a respondent with the answer $s$, the value
is $\sum_s \ell_\omega(s) q_s(s')$. It stands for the average predicted share of $s'$ among the
respondents in the world $\omega$ who each give the answer of their own signal, in the limit of many
respondents in which each answer has the share given by its probability.

Source: in substance, the average predicted frequency of an answer is that of D. Prelec, H. S. Seung
and J. McCoy, *A solution to the single-question crowd wisdom problem*, Nature 541 (2017). Written
here for the common-prior signal model. -/
noncomputable def meanPrediction (M : SignalModel Ω S) (ω : Ω) (s' : S) : ℝ :=
  ∑ s, M.lik ω s * M.peerPosterior s s'

variable (M : SignalModel Bool Bool)

/-! ### Two worlds and two answers -/

-- The posterior of the world `true` and that of the world `false` sum to one.
private lemma statePosterior_false (s : Bool) :
    M.statePosterior s false = 1 - M.statePosterior s true := by
  have := M.sum_statePosterior s
  rw [Fintype.sum_bool] at this
  linarith

-- The likelihoods of the two answers sum to one.
private lemma lik_false (ω : Bool) : M.lik ω false = 1 - M.lik ω true := by
  have := M.lik_sum ω
  rw [Fintype.sum_bool] at this
  linarith

-- The predictions of the two answers sum to one.
private lemma peerPosterior_false (s : Bool) :
    M.peerPosterior s false = 1 - M.peerPosterior s true := by
  have := M.sum_peerPosterior s
  rw [Fintype.sum_bool] at this
  linarith

-- The mean predictions of the two answers sum to one.
private lemma meanPrediction_false (ω : Bool) :
    meanPrediction M ω false = 1 - meanPrediction M ω true := by
  simp only [meanPrediction, Fintype.sum_bool, peerPosterior_false, lik_false]
  ring

/-! ### Documented results -/

/-- **When the answer $\mathsf{true}$ is more likely in the world $\mathsf{true}$, every
respondent's predicted share of that answer lies strictly between its probabilities $\beta$ and
$\alpha$ in the two worlds.** Two worlds, $\mathsf{true}$ and $\mathsf{false}$, have positive prior
probabilities, and in each world every respondent independently receives one of two answers as its
evidence, the answer $\mathsf{true}$ with probability $\alpha$ in the world $\mathsf{true}$ and
$\beta$ in the world $\mathsf{false}$, every probability of an answer positive. A respondent gives
its answer and predicts, by Bayes' rule from its answer, the share of the other respondents who give
each answer. Let $\beta < \alpha$. Then for each answer $s$ of a respondent, its predicted share
$q_s$ of the answer $\mathsf{true}$ satisfies $\beta < q_s < \alpha$.

Source: in substance, the model and the predictions of D. Prelec, H. S. Seung and J. McCoy, *A
solution to the single-question crowd wisdom problem*, Nature 541 (2017). Derived here: the strict
bounds, with their proof. -/
theorem lik_false_lt_peerPosterior_lt (h : M.lik false true < M.lik true true) (s : Bool) :
    M.lik false true < M.peerPosterior s true ∧ M.peerPosterior s true < M.lik true true := by
  rw [M.peerPosterior_eq_sum, Fintype.sum_bool, statePosterior_false]
  have hq0 := M.statePosterior_pos s true
  have hq1 := M.statePosterior_pos s false
  rw [statePosterior_false] at hq1
  constructor <;> nlinarith

/-- **When the answer $\mathsf{true}$ is more likely in the world $\mathsf{true}$, the answer whose
actual share exceeds its average predicted share is exactly the true world, for every prior.** Two
worlds, $\mathsf{true}$ and $\mathsf{false}$, have positive prior probabilities, and in each world
every respondent independently receives one of two answers as its evidence, the answer
$\mathsf{true}$ with probability $\alpha$ in the world $\mathsf{true}$ and $\beta$ in the world
$\mathsf{false}$, every probability of an answer positive. A respondent gives its answer and
predicts, by Bayes' rule from its answer, the share of the other respondents who give each answer.
Let $\beta < \alpha$. In each world $\omega$, an answer $s$ has an actual share $\ell_\omega(s)$
larger than its average predicted share $\sum_{s''} \ell_\omega(s'') q_{s''}(s)$ if and only if
$s = \omega$: in the world $\mathsf{true}$ the actual share $\alpha$ of the answer $\mathsf{true}$
exceeds its average prediction, and in the world $\mathsf{false}$ the actual share $\beta$ falls
below it.

Source: in substance, that the surprisingly popular answer is right is in D. Prelec, H. S. Seung and
J. McCoy, *A solution to the single-question crowd wisdom problem*, Nature 541 (2017). Derived here:
the statement in the common-prior signal model, with its proof. -/
theorem meanPrediction_lt_lik_iff (h : M.lik false true < M.lik true true) (ω s : Bool) :
    meanPrediction M ω s < M.lik ω s ↔ s = ω := by
  -- the mean prediction of the answer `true` lies strictly between the two likelihoods
  have hb : ∀ ω, M.lik false true < meanPrediction M ω true ∧
      meanPrediction M ω true < M.lik true true := by
    intro ω
    have h0 := lik_false_lt_peerPosterior_lt M h false
    have h1 := lik_false_lt_peerPosterior_lt M h true
    have hl0 := M.lik_pos ω false
    have hl1 := M.lik_pos ω true
    have hsum : M.lik ω false + M.lik ω true = 1 := by
      have := M.lik_sum ω; rwa [Fintype.sum_bool, add_comm] at this
    simp only [meanPrediction, Fintype.sum_bool]
    obtain ⟨a0, b0⟩ := h0
    obtain ⟨a1, b1⟩ := h1
    have e1 : M.lik ω false * M.lik false true + M.lik ω true * M.lik false true =
        M.lik false true := by rw [← add_mul, hsum, one_mul]
    have e2 : M.lik ω false * M.lik true true + M.lik ω true * M.lik true true =
        M.lik true true := by rw [← add_mul, hsum, one_mul]
    constructor
    · linarith [mul_lt_mul_of_pos_left a0 hl0, mul_lt_mul_of_pos_left a1 hl1]
    · linarith [mul_lt_mul_of_pos_left b0 hl0, mul_lt_mul_of_pos_left b1 hl1]
  cases ω <;> cases s
  · simp only [iff_true]
    rw [meanPrediction_false, lik_false]
    linarith [(hb false).1]
  · simp only [Bool.true_eq_false, iff_false, not_lt]
    exact (hb false).1.le
  · simp only [Bool.false_eq_true, iff_false, not_lt]
    rw [meanPrediction_false, lik_false]
    linarith [(hb true).2]
  · simp only [iff_true]
    exact (hb true).2

/-- **In a common-prior model with two worlds and two answers, the majority answer is right in the
world $\mathsf{true}$ exactly when $\alpha > 1/2$, and in the world $\mathsf{false}$ exactly when
$\beta < 1/2$.** Two worlds, $\mathsf{true}$ and $\mathsf{false}$, have positive prior
probabilities, and in each world every respondent independently receives one of two answers as its
evidence, the answer $\mathsf{true}$ with probability $\alpha$ in the world $\mathsf{true}$ and
$\beta$ in the world $\mathsf{false}$, every probability of an answer positive. A respondent gives
its answer and predicts, by Bayes' rule from its answer, the share of the other respondents who give
each answer. Then in the world $\mathsf{true}$ the answer $\mathsf{true}$ has the larger share if
and only if $\alpha > 1/2$, and in the world $\mathsf{false}$ the answer $\mathsf{false}$ has the
larger share if and only if $\beta < 1/2$.

Source: in substance, the comparison with the majority is in D. Prelec, H. S. Seung and J. McCoy, *A
solution to the single-question crowd wisdom problem*, Nature 541 (2017). Derived here: the
statement, with its proof. -/
theorem majority_iff :
    (M.lik true false < M.lik true true ↔ 1 / 2 < M.lik true true) ∧
      (M.lik false true < M.lik false false ↔ M.lik false true < 1 / 2) := by
  rw [lik_false M true, lik_false M false]
  constructor <;> constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.SurprisinglyPopular

end
