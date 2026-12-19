/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Mathlib.Probability.Independence.Basic

/-!
# Thompson sampling for Bernoulli bandits

Bernoulli Thompson sampling with independent uniform priors: after a finite history, draw a
parameter for every arm independently from its Beta posterior and play an arm of largest draw.
Rewards equal to `1` are successes and all other rewards are failures.

## Main definitions

* `successCount i h`: the number of rounds of the history `h` in which arm `i` was played and the
  reward was `1`.
* `thompsonDraw h`: the product of the laws `Beta(1 + s_i, 1 + n_i - s_i)` over the arms.
* `thompsonWinner q`: an arm of largest score, with a fixed choice among tied arms.
* `thompsonSampling`: the policy that plays `thompsonWinner` of a draw from `thompsonDraw h`.

## Main statements

* `thompsonDraw_ae_injective`: the draws of distinct arms differ almost surely.
* `thompsonSampling_probability_matching`: the policy plays arm `i` with the probability that its
  draw beats the draw of every other arm.
* `condDistrib_thompsonSampling`: the same formula for the conditional law of the next arm under
  the canonical bandit model, almost surely in the history.

## References

* S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5),
  2017, DOI 10.1145/3088510; corrected author copy
  http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1
  (p. A:4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k t : ℕ}

/-- **Success count of an arm.** For an arm $i$ and a history $h$ of $t$ rounds, $s_i(h)$ is the
number of rounds of $h$ in which arm $i$ was played and the reward was exactly $1$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 and Algorithm 1 (p. A:4), and
Definition 2.2 (p. A:7) (the number $S_i(t)$ of successes among the plays of arm $i$ in the
Bernoulli bandit); the source counts only binary rewards. -/
noncomputable def successCount (i : Fin k) (h : History k t) : ℕ :=
  (univ.filter fun s ↦ (h s).1 = i ∧ (h s).2 = 1).card

/-- **Successes are at most pulls.** For every arm $i$ and history $h$, the success count is at
most the pull count: $s_i(h) \le n_i(h)$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definition 2.2 (p. A:7) ($S_i(t)$ is
the number of successes among the $k_i(t)$ plays of arm $i$); the source does not state this
inequality as a result. -/
theorem successCount_le_pullCount (i : Fin k) (h : History k t) :
    successCount i h ≤ pullCount i h := by
  apply card_le_card
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩

/-- **Measurability of the success count.** For every arm $i$, the map $h \mapsto s_i(h)$ from
histories of $t$ rounds to $\mathbb{N}$ is measurable.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Definition 2.2 (p. A:7) (the success
count $S_i(t)$); the source does not state measurability. -/
@[fun_prop] theorem measurable_successCount (i : Fin k) :
    Measurable (successCount i : History k t → ℕ) := by
  change Measurable fun h : History k t ↦ (univ.filter fun s ↦ (h s).1 = i ∧ (h s).2 = 1).card
  simp_rw [card_filter]
  exact Finset.measurable_sum _ fun s _ ↦ Measurable.ite
    (((measurable_pi_apply s).fst (measurableSet_singleton i)).inter
      ((measurable_pi_apply s).snd (measurableSet_singleton (1 : ℝ))))
    measurable_const measurable_const

/-- **Independent Beta draws of Bernoulli Thompson sampling.** For a history $h$, let $n_i(h)$ be
the number of pulls of arm $i$ and $s_i(h)$ its success count. The law of the draws is the
product on $\mathbb{R}^k$

$$\Pi_h = \bigotimes_i \mathrm{Beta}\big(1 + s_i(h),\ 1 + (n_i(h) - s_i(h))\big).$$

Every reward other than $1$ counts as a failure.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1
(p. A:4) (independent samples from $\mathrm{Beta}(S_i + 1, F_i + 1)$ for binary rewards); the
source does not treat rewards other than $0$ and $1$ this way. -/
noncomputable def thompsonDraw (h : History k t) : Measure (Fin k → ℝ) :=
  Measure.pi fun i ↦ betaMeasure (1 + successCount i h) (1 + (pullCount i h - successCount i h : ℕ))

/-- **The draw law is a probability measure.** For every history $h$, the product $\Pi_h$ of the
Beta laws of the arms is a probability measure on $\mathbb{R}^k$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (one sample per
arm from its Beta law); the source does not state this as a result. -/
instance instIsProbabilityMeasureThompsonDraw (h : History k t) :
    IsProbabilityMeasure (thompsonDraw h) := by
  unfold thompsonDraw
  let (i : Fin k) := isProbabilityMeasureBeta (α := 1 + successCount i h)
    (β := 1 + (pullCount i h - successCount i h : ℕ)) (by positivity) (by positivity)
  infer_instance

/-- **Measurability of the draw law.** The map $h \mapsto \Pi_h$ from histories of $t$ rounds to
the probability measures on $\mathbb{R}^k$ is measurable.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (the sampling law
as a function of the history); the source does not state measurability. -/
theorem measurable_thompsonDraw : Measurable (thompsonDraw : History k t → _) := by
  let f (c : Fin k → ℕ × ℕ) := Measure.pi fun i ↦
    betaMeasure (1 + (c i).1) (1 + ((c i).2 - (c i).1 : ℕ))
  let c (h : History k t) (i : Fin k) := (successCount i h, pullCount i h)
  have hc : Measurable c := measurable_pi_iff.2 fun i ↦
    (measurable_successCount i).prodMk (measurable_pullCount i)
  change Measurable (f ∘ c)
  exact (measurable_of_countable f).comp hc

/-- **The draw law is the product of conjugate posteriors.** For every history $h$, $\Pi_h$ is the
product over the arms of the posterior of the uniform prior $\mathrm{Beta}(1, 1)$ after
observing $s_i(h)$ successes in $n_i(h)$ trials of the binomial model:

$$\Pi_h = \bigotimes_i \big(\mathrm{Bin}(n_i(h), \cdot)^\dagger \mathrm{Beta}(1, 1)\big)(s_i(h)),$$

where $\kappa^\dagger \mu$ denotes the posterior kernel of the prior $\mu$ and the likelihood
kernel $\kappa$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:4) (with prior
$\mathrm{Beta}(\alpha, \beta)$ and a Bernoulli trial, the posterior is
$\mathrm{Beta}(\alpha + 1, \beta)$ or $\mathrm{Beta}(\alpha, \beta + 1)$); the source does not
state this product form. -/
theorem thompsonDraw_eq_pi_posterior (h : History k t) :
    haveI := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
    thompsonDraw h = Measure.pi fun i ↦
      ((Bayesian.binomialKernel (pullCount i h))†(betaMeasure 1 1)) (successCount i h) := by
  let := isProbabilityMeasureBeta (α := 1) (β := 1) zero_lt_one zero_lt_one
  simp only [Bayesian.posterior_binomialKernel_betaMeasure zero_lt_one zero_lt_one
    (successCount_le_pullCount _ _), thompsonDraw]

/-- **Maximizer of the Thompson scores.** For $k \ge 1$ arms and a real score $q_i$ for each arm
$i$, an arm $i$ with $q_j \le q_i$ for every arm $j$, chosen by a fixed rule among tied arms.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (play
$\arg\max_i \theta_i(t)$); the source does not specify a rule for ties. -/
noncomputable def thompsonWinner [NeZero k] (q : Fin k → ℝ) : Fin k :=
  let b := fun i ↦ if ∀ j, q j ≤ q i then true else false
  if h : ∃ i, b i = true then h.choose else 0

/-- **Measurability of the maximizer.** For $k \ge 1$ arms, the map $q \mapsto$
`thompsonWinner q` from $\mathbb{R}^k$ to the arms is measurable.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (the arm of
largest sample); the source does not state measurability. -/
theorem measurable_thompsonWinner [NeZero k] : Measurable (thompsonWinner (k := k)) := by
  let f (b : Fin k → Bool) := if h : ∃ i, b i = true then h.choose else (0 : Fin k)
  change Measurable (f ∘ fun (q : Fin k → ℝ) (i : Fin k) ↦ if ∀ j, q j ≤ q i then true else false)
  apply (measurable_of_countable f).comp
  refine measurable_pi_iff.2 fun i ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOfPred.mpr (Measurable.forall fun j ↦
    measurableSet_setOfPred.mp (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)))

private theorem le_thompsonWinner [NeZero k] (q : Fin k → ℝ) (j : Fin k) :
    q j ≤ q (thompsonWinner q) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (s := (univ : Finset (Fin k))) univ_nonempty q
  have hex : ∃ i : Fin k, (if ∀ j, q j ≤ q i then true else false) = true := by
    refine ⟨i, ite_eq_left fun j ↦ ?_⟩
    simpa only [hi] using (le_sup' q (mem_univ j))
  simp only [thompsonWinner, dite_eq_left hex]
  exact (show ∀ l, q l ≤ q hex.choose from by simpa using hex.choose_spec) j

/-- **Bernoulli Thompson sampling.** The policy on $k \ge 1$ arms whose kernel after a history
$h$ of $t$ rounds is the law of `thompsonWinner` $q$ for $q$ drawn from
$\Pi_h = \bigotimes_i \mathrm{Beta}(1 + s_i(h), 1 + (n_i(h) - s_i(h)))$: starting from independent
$\mathrm{Beta}(1, 1)$ priors, it samples a parameter for every arm independently from its Beta
posterior and plays an arm of largest sample, with a fixed rule among tied arms. A reward equal
to $1$ is a success and every other reward is a failure. The source's extension to rewards in
$[0, 1]$, which tosses a coin with bias equal to the observed reward and updates with the
outcome of the toss, is not modelled.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) and Algorithm 1
(p. A:4) (Thompson Sampling using Beta priors for the Bernoulli bandit, and the coin toss for
rewards in $[0, 1]$, p. A:4); the source does not specify a rule for ties. -/
noncomputable def thompsonSampling [NeZero k] : Policy k where
  kernel t := ⟨fun h : History k t ↦ (thompsonDraw h).map thompsonWinner,
    (Measure.measurable_map _ measurable_thompsonWinner).comp measurable_thompsonDraw⟩
  isMarkovKernel_kernel t := ⟨fun h : History k t ↦
    (Measure.isProbabilityMeasure_map_iff measurable_thompsonWinner.aemeasurable).2
      (instIsProbabilityMeasureThompsonDraw h)⟩

/-- **No ties between Thompson draws.** For every history $h$, the draws of distinct arms differ
almost surely:

$$\Pi_h\big(\{q \in \mathbb{R}^k : q_i \ne q_j \text{ for all arms } i \ne j\}\big) = 1,$$

including when two arms have the same success and failure counts.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Algorithm 1 (p. A:4) (independent Beta
samples and the arm of largest sample); the source does not state that ties have probability
zero. -/
theorem thompsonDraw_ae_injective (h : History k t) :
    ∀ᵐ q ∂thompsonDraw h, Function.Injective q := by
  let μ (i : Fin k) := betaMeasure (1 + successCount i h)
    (1 + (pullCount i h - successCount i h : ℕ))
  let (i : Fin k) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  let (i : Fin k) : NullSingletonClass (μ i) := by unfold μ betaMeasure; infer_instance
  have hind : iIndepFun (fun i (q : Fin k → ℝ) ↦ q i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hpair (i j : Fin k) (hij : i ≠ j) : ∀ᵐ q ∂Measure.pi μ, q i ≠ q j := by
    rw [ae_iff]
    have hm := (hind.indepFun hij).map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq] at hm
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_diagonal
    have hz := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {p | p.1 = p.2}) hm
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD,
      Measure.prod_apply hD] at hz
    simpa [Set.preimage, not_not] using hz
  change ∀ᵐ q ∂Measure.pi μ, ∀ ⦃i j⦄, q i = q j → i = j
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  · filter_upwards [hpair i j hij] with q hq h using (hq h).elim

/-- **Probability matching of Bernoulli Thompson sampling.** For $k \ge 1$ arms, every history
$h$ of $t$ rounds and every arm $i$, the policy plays $i$ with the probability that the draw of
$i$ is strictly larger than the draw of every other arm:

$$\pi_t(\{i\} \mid h) = \Pi_h(\{q \in \mathbb{R}^k : q_j < q_i \text{ for all } j \ne i\}).$$

Here $\pi_t(\cdot \mid h)$ is the kernel of `thompsonSampling` after $h$, and
$\Pi_h = \bigotimes_j \mathrm{Beta}(1 + s_j(h), 1 + (n_j(h) - s_j(h)))$, where $s_j(h)$ and
$n_j(h)$ are the success and pull counts of arm $j$; every reward other than $1$ counts as a
failure.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:3) (play an arm according
to its posterior probability of being the best arm, by sampling every arm and playing the
largest sample) and Algorithm 1 (p. A:4); the source does not state this identity with a fixed
tie rule. -/
theorem thompsonSampling_probability_matching [NeZero k] (h : History k t) (i : Fin k) :
    (thompsonSampling.kernel t h) {i} = (thompsonDraw h) {q | ∀ j, j ≠ i → q j < q i} := by
  change (thompsonDraw h).map thompsonWinner {i} = _
  rw [Measure.map_apply measurable_thompsonWinner (measurableSet_singleton i)]
  apply measure_congr
  filter_upwards [thompsonDraw_ae_injective h] with q hq
  change thompsonWinner q = i ↔ ∀ j, j ≠ i → q j < q i
  constructor
  · rintro rfl j hj
    exact lt_of_le_of_ne (le_thompsonWinner q j) (fun he ↦ hj (hq he))
  · intro hi
    by_contra hne
    exact (hi _ hne).not_ge (le_thompsonWinner q i)

/-- **Conditional allocation of Bernoulli Thompson sampling in the canonical bandit model.** Let
$\nu$ be any stochastic bandit with $k \ge 1$ arms (its rewards need not be binary), let
$\mathbb{P}$ be the canonical law of $n$ rounds of `thompsonSampling` on $\nu$, let $u < n$, and
let $A_{u+1}$ be the arm of round $u + 1$ and $H_u$ the history of the first $u$ rounds. For every
arm $i$ and for almost every history $h$ of $u$ rounds under the canonical law of $u$ rounds,

$$\mathbb{P}(A_{u+1} = i \mid H_u = h) = \Pi_h(\{q : q_j < q_i \text{ for all } j \ne i\}).$$

Here the left side is the conditional law `condDistrib` of $A_{u+1}$ given $H_u$, defined up to
almost sure equality, and
$\Pi_h = \bigotimes_j \mathrm{Beta}(1 + s_j(h), 1 + (n_j(h) - s_j(h)))$ on $\mathbb{R}^k$, where
$s_j(h)$ and $n_j(h)$ are the success and pull counts of arm $j$; every reward other than $1$
counts as a failure.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM
64(5), 2017, DOI 10.1145/3088510; corrected author copy
http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (pp. A:3–A:4) (probability
matching in the Bernoulli model) and Algorithm 1 (p. A:4); the source does not state this
conditional-law formulation, nor for arbitrary reward laws. -/
theorem condDistrib_thompsonSampling [NeZero k] (ν : StochasticBandit k) {n : ℕ} (u : Fin n)
    (i : Fin k) :
    let P := canonicalLaw ν thompsonSampling n
    ∀ᵐ h ∂canonicalLaw ν thompsonSampling u,
      condDistrib (fun H : History k n ↦ (H u).1) (Fin.take u u.isLt.le) P h {i} =
        thompsonDraw h {q | ∀ j, j ≠ i → q j < q i} := by
  let P := canonicalLaw ν thompsonSampling n
  have hm : P.map id = P := Measure.map_id
  have hc := ((map_eq_canonicalLaw_iff ν thompsonSampling P (H := id) measurable_id).mp hm u).1
  change condDistrib (fun H : History k n ↦ (H u).1) (Fin.take u u.isLt.le) P
    =ᵐ[P.map (Fin.take u u.isLt.le)] thompsonSampling.kernel u at hc
  rw [map_take_canonicalLaw ν thompsonSampling u.isLt.le] at hc
  filter_upwards [hc] with h hh
  rw [hh, thompsonSampling_probability_matching]

end Cslib.MachineLearning.Bandit
