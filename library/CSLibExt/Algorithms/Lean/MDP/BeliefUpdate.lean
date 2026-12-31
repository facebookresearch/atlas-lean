/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

/-!
# Belief update in a partially observable Markov decision process

For a finite POMDP with transition probabilities $P(s' \mid s, a)$ and observation probabilities
$Z(o \mid s', a)$, the predictive probability of an observation $o$ after an action $a$ from a
belief $b$ is $\Pr(o \mid b, a) = \sum_{s'} Z(o \mid s', a) \sum_s P(s' \mid s, a) \, b(s)$, and
when it is positive the updated belief is

$$\tau(b, a, o)(s') = \frac{Z(o \mid s', a) \sum_s P(s' \mid s, a) \, b(s)}{\Pr(o \mid b, a)}.$$

The update is undefined for an observation of zero predictive probability: it takes a proof of
positivity as an argument, so no convention for that case is chosen.

**Setting.** The POMDP is that of `PartiallyObservable`: `M.prob s a s'` is $P(s' \mid s, a)$ and
`M.obs a s' o` is $Z(o \mid s', a)$. A belief is a function from states to reals; the statements
say when it is a probability distribution.

* `POMDP.predictiveProb`, `POMDP.beliefUpdate`: the definitions.
* `POMDP.predictiveProb_nonneg`, `POMDP.sum_predictiveProb`: for a stochastic POMDP and a
  probability distribution, the predictive probabilities form a distribution on observations.
* `POMDP.beliefUpdate_nonneg`, `POMDP.sum_beliefUpdate`: the updated belief is a probability
  distribution.

## References

* L. P. Kaelbling, M. L. Littman and A. R. Cassandra, *Planning and acting in partially observable
  stochastic domains*, Artificial Intelligence 101 (1998), Section 3.3, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset
open MathlibExt.Probability.FiniteStatisticalDistance (mixtureMass sum_mixtureMass_eq_one)
open MathlibExt.Probability.Statistics.Bayesian

universe u

variable {S A O : Type u} [Fintype S] [Fintype O]

/-- **The predictive probability of an observation.** For a finite POMDP, a belief $b$, an action
$a$ and an observation $o$,
$\Pr(o \mid b, a) = \sum_{s'} Z(o \mid s', a) \sum_s P(s' \mid s, a) \, b(s)$.

Source: L. P. Kaelbling, M. L. Littman and A. R. Cassandra, *Planning and acting in partially
observable stochastic domains*, Artificial Intelligence 101 (1998), Section 3.3, in substance.
Introduced here, as notation: this definition. -/
def POMDP.predictiveProb (M : POMDP S A O ℝ) (b : S → ℝ) (a : A) (o : O) : ℝ :=
  ∑ s', M.obs a s' o * ∑ s, M.prob s a s' * b s

/-- **The belief update.** For a finite POMDP, a belief $b$, an action $a$ and an observation $o$ of
positive predictive probability, the updated belief
$\tau(b, a, o)(s') = Z(o \mid s', a) \sum_s P(s' \mid s, a) \, b(s) / \Pr(o \mid b, a)$. It is
undefined when the predictive probability is zero.

Source: L. P. Kaelbling, M. L. Littman and A. R. Cassandra, *Planning and acting in partially
observable stochastic domains*, Artificial Intelligence 101 (1998), Section 3.3, the state
estimator, in substance. Introduced here, as notation: this definition. -/
noncomputable def POMDP.beliefUpdate (M : POMDP S A O ℝ) (b : S → ℝ) (a : A) (o : O)
    (_h : 0 < M.predictiveProb b a o) : S → ℝ :=
  fun s' => M.obs a s' o * (∑ s, M.prob s a s' * b s) / M.predictiveProb b a o

variable {M : POMDP S A O ℝ} {b : S → ℝ}

/-- **For a stochastic POMDP and a nonnegative belief, every predictive probability is
nonnegative.**

Source: derived here, from the nonnegativity of a finite evidence (finiteEvidence_nonneg). -/
theorem POMDP.predictiveProb_nonneg (hM : M.Stochastic) (hb : ∀ s, 0 ≤ b s) (a : A) (o : O) :
    0 ≤ M.predictiveProb b a o :=
  finiteEvidence_nonneg (π := fun s' => M.obs a s' o) (fun s' => hM.2.1 a s' o)
    fun s' => sum_nonneg fun s _ => mul_nonneg (hM.1.1 s a s') (hb s)

/-- **For a stochastic POMDP and a belief that sums to one, the predictive probabilities of the
observations after any action sum to one.** They are the outcome masses of the mixture of the
observation laws with the weights of the next state, itself a mixture of the transition laws with
the weights of the belief.

Source: derived here, from the total mass one of a finite mixture (sum_mixtureMass_eq_one). -/
theorem POMDP.sum_predictiveProb (hM : M.Stochastic) (hb : ∑ s, b s = 1) (a : A) :
    ∑ o, M.predictiveProb b a o = 1 := by
  rw [← sum_mixtureMass_eq_one (sum_mixtureMass_eq_one hb fun s => hM.1.2 s a) (hM.2.2 a)]
  refine sum_congr rfl fun o _ => sum_congr rfl fun s' _ => ?_
  rw [mul_comm]
  exact congrArg (· * M.obs a s' o) (sum_congr rfl fun s _ => mul_comm _ _)

/-- **For a stochastic POMDP and a nonnegative belief, the updated belief is nonnegative.**

Source: derived here, from the nonnegativity of a finite Bayes posterior
(finitePosterior_nonneg). -/
theorem POMDP.beliefUpdate_nonneg (hM : M.Stochastic) (hb : ∀ s, 0 ≤ b s) {a : A} {o : O}
    (h : 0 < M.predictiveProb b a o) (s' : S) : 0 ≤ M.beliefUpdate b a o h s' :=
  finitePosterior_nonneg (π := fun s' => M.obs a s' o) (fun s' => hM.2.1 a s' o)
    (fun s' => sum_nonneg fun s _ => mul_nonneg (hM.1.1 s a s') (hb s)) s'

omit [Fintype O] in
/-- **The updated belief sums to one.** It is the finite Bayes posterior of the next state for the
weights $Z(o \mid s', a)$ and $\sum_s P(s' \mid s, a) \, b(s)$, normalized by its evidence, the
predictive probability of $o$.

Source: derived here, from the normalization of a finite Bayes posterior (sum_finitePosterior). -/
theorem POMDP.sum_beliefUpdate {a : A} {o : O} (h : 0 < M.predictiveProb b a o) :
    ∑ s', M.beliefUpdate b a o h s' = 1 :=
  sum_finitePosterior (π := fun s' => M.obs a s' o) (L := fun s' => ∑ s, M.prob s a s' * b s) h.ne'

end Cslib.Algorithms.Lean.MarkovDecision
