/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.Tuple.Take
import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork
import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DefEqTransformations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # Rewarding surprise or rewarding what was learned

An agent without a goal can be told to look for what surprises it. In front of a source of pure
noise, like a television without signal, it is surprised at every moment and learns nothing. This
module compares that reward with the reward for what the agent learns about the world.

The world is one of finitely many hypotheses $\theta$, drawn from prior weights
$\rho(\theta) \ge 0$ of sum one. In each round the agent chooses an action $a$ and sees an
observation $o$ drawn from the law $p_\theta(\cdot \mid a)$ of a finite set of observations. A
belief $\sigma$ on the hypotheses gives the predictive law
$\bar p(o \mid a) = \sum_\theta \sigma(\theta) p_\theta(o \mid a)$ and, after the observation $o$,
the posterior $\sigma^{a,o}(\theta) = \sigma(\theta) p_\theta(o \mid a) / \bar p(o \mid a)$. The
surprise of $o$ is $-\log \bar p(o \mid a)$ and its information gain is the relative entropy
$\mathrm{KL}(\sigma^{a,o} \,\|\, \sigma) = \sum_\theta \sigma^{a,o}(\theta)
\log(\sigma^{a,o}(\theta)/\sigma(\theta))$. Logarithms are natural and $0 \log 0 = 0$; the entropy
of a law $q$ is $H(q) = -\sum_x q(x) \log q(x)$. An observation of predictive probability $0$ has
the posterior $0$; it contributes nothing to the means under the predictive law, whose terms are
multiplied by its probability.

* `surprise_eq_informationGain_add_noise`: for one action and one belief, the mean surprise is the
  mean information gain plus the mean entropy $\sum_\theta \sigma(\theta) H(p_\theta(\cdot \mid
  a))$ of the noise. The mean gain is $H(\sigma)$ minus the mean entropy of the posterior, and it is
  nonnegative; the mean surprise is at least any lower bound on the entropies of the noise.
* `expected_sum_informationGain`: for every policy, random and depending on the past, and every
  number $T$ of rounds, the information gains add up on average to $H(\rho)$ minus the mean entropy
  of the last posterior, so at most $H(\rho) \le \log N$ for $N$ hypotheses; the surprises add up
  on average to the gains plus the entropies of the noise, hence to at least $h$ times the mean
  number of plays of an action whose noise has entropy at least $h$ under every hypothesis.
* `coin_and_look`: a hidden bit, a fair coin and an exact look at the bit. For every belief the
  coin has mean surprise $\log 2$ and mean gain $0$, and the look has mean surprise and mean gain
  both equal to the entropy of the belief. After one look the belief is a point mass, which every
  later observation of positive predictive probability keeps, and the look then brings neither
  surprise nor gain on average.

**Reading.** An agent rewarded for surprise is paid at least $h$ on average each time it plays an
action whose noise has entropy at least $h$, whatever it knows: it can stay in front of the noise
for ever. In the example, one look at the bit leaves the coin with mean surprise $\log 2$ against
$0$ for the look, so an agent that plays the action of largest mean surprise ends in front of the
coin. An agent rewarded for information gain cannot be paid more than $\log N$ on average in all,
whatever it does and however long it plays: for $T \ge 1$ rounds its mean gain per round is at most
$(\log N)/T$. In the example the coin never brings more gain than the look. The total bound holds
on average only: a single unlikely observation can bring a gain above $\log N$. Nothing is claimed
on how to choose actions well, and the agent's model is exact: the hypotheses, the prior and the
laws of the observations are known to it; learned models of the world are not treated.

## References

* Y. Burda, H. Edwards, D. Pathak, A. Storkey, T. Darrell and A. A. Efros, *Large-Scale Study of
  Curiosity-Driven Learning*, ICLR 2019 (not read; unverified)
* D. Jarrett, C. Tallec, F. Altché, T. Mesnard, R. Munos and M. Valko, *Curiosity in Hindsight:
  Intrinsic Exploration in Stochastic Environments*, arXiv:2211.10515, 2022 (not read; unverified)
-/

@[expose] public section

open Finset Real MathlibExt.Probability.Statistics.Bayesian

namespace CSLibExt.MachineLearning.SurpriseAndInformationGain

variable {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]

-- Evidence times posterior is prior times likelihood, also at zero evidence when the prior and
-- the likelihood are nonnegative.
private theorem finiteEvidence_mul_finitePosterior {σ L : Θ → ℝ} (hσ : ∀ θ, 0 ≤ σ θ)
    (hL : ∀ θ, 0 ≤ L θ) (θ : Θ) :
    finiteEvidence σ L * finitePosterior σ L θ = σ θ * L θ := by
  by_cases hE : finiteEvidence σ L = 0
  · have h0 : ∀ θ' ∈ univ, σ θ' * L θ' = 0 :=
      (sum_eq_zero_iff_of_nonneg fun θ' _ ↦ mul_nonneg (hσ θ') (hL θ')).1 hE
    rw [hE, zero_mul, h0 θ (mem_univ θ)]
  · rw [finitePosterior, mul_div_cancel₀ _ hE]

-- The predictive probabilities of the observations sum to one.
private theorem sum_finiteEvidence {σ : Θ → ℝ} (hσ1 : ∑ θ, σ θ = 1) {q : Θ → O → ℝ}
    (hq1 : ∀ θ, ∑ o, q θ o = 1) : ∑ o, finiteEvidence σ (fun θ ↦ q θ o) = 1 := by
  simp only [finiteEvidence]
  rw [sum_comm]
  simp_rw [← mul_sum, hq1, mul_one, hσ1]

-- The posteriors average to the belief under the predictive law.
private theorem sum_finiteEvidence_mul_finitePosterior {σ : Θ → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ)
    {q : Θ → O → ℝ} (hq0 : ∀ θ o, 0 ≤ q θ o) (hq1 : ∀ θ, ∑ o, q θ o = 1) (θ : Θ) :
    ∑ o, finiteEvidence σ (fun θ ↦ q θ o) * finitePosterior σ (fun θ ↦ q θ o) θ = σ θ := by
  simp_rw [finiteEvidence_mul_finitePosterior hσ0 (fun θ ↦ hq0 θ _), ← mul_sum, hq1, mul_one]

-- The first three facts of the one-step theorem, for a belief `σ` and the observation laws `q`.
private theorem step_identities {σ : Θ → ℝ} (hσ0 : ∀ θ, 0 ≤ σ θ) (hσ1 : ∑ θ, σ θ = 1)
    {q : Θ → O → ℝ} (hq0 : ∀ θ o, 0 ≤ q θ o) (hq1 : ∀ θ, ∑ o, q θ o = 1) :
    (∑ o, negMulLog (finiteEvidence σ (fun θ ↦ q θ o)) =
      (∑ o, finiteEvidence σ (fun θ ↦ q θ o) * ∑ θ, finitePosterior σ (fun θ ↦ q θ o) θ *
        log (finitePosterior σ (fun θ ↦ q θ o) θ / σ θ)) +
      ∑ θ, σ θ * ∑ o, negMulLog (q θ o)) ∧
    (∑ o, finiteEvidence σ (fun θ ↦ q θ o) * ∑ θ, finitePosterior σ (fun θ ↦ q θ o) θ *
        log (finitePosterior σ (fun θ ↦ q θ o) θ / σ θ)) =
      ∑ θ, negMulLog (σ θ) - ∑ o, finiteEvidence σ (fun θ ↦ q θ o) *
        ∑ θ, negMulLog (finitePosterior σ (fun θ ↦ q θ o) θ) ∧
    0 ≤ ∑ o, finiteEvidence σ (fun θ ↦ q θ o) * ∑ θ, finitePosterior σ (fun θ ↦ q θ o) θ *
        log (finitePosterior σ (fun θ ↦ q θ o) θ / σ θ) := by
  set pred : O → ℝ := fun o ↦ finiteEvidence σ (fun θ ↦ q θ o) with hpred
  set post : O → Θ → ℝ := fun o ↦ finitePosterior σ (fun θ ↦ q θ o) with hpost
  have hpp : ∀ o θ, pred o * post o θ = σ θ * q θ o := fun o θ ↦
    finiteEvidence_mul_finitePosterior hσ0 (fun θ ↦ hq0 θ o) θ
  have hpred0 : ∀ o, 0 ≤ pred o := fun o ↦ finiteEvidence_nonneg hσ0 fun θ ↦ hq0 θ o
  have hpost0 : ∀ o θ, 0 ≤ post o θ := fun o θ ↦
    finitePosterior_nonneg hσ0 (fun θ ↦ hq0 θ o) θ
  have hsumpost : ∀ o, pred o ≠ 0 → ∑ θ, post o θ = 1 := fun o h ↦ sum_finitePosterior h
  -- The information gain in entropy form.
  have hgain : ∑ o, pred o * ∑ θ, post o θ * log (post o θ / σ θ) =
      ∑ θ, negMulLog (σ θ) - ∑ o, pred o * ∑ θ, negMulLog (post o θ) := by
    have hterm : ∀ o θ, pred o * (post o θ * log (post o θ / σ θ)) =
        -(pred o * negMulLog (post o θ)) - σ θ * q θ o * log (σ θ) := by
      intro o θ
      by_cases h0 : post o θ = 0
      · have : σ θ * q θ o = 0 := by rw [← hpp, h0, mul_zero]
        rw [h0, this]
        simp
      · have hσθ : σ θ ≠ 0 := by
          intro h
          apply h0
          simp only [hpost, finitePosterior, h, zero_mul, zero_div]
        rw [log_div h0 hσθ, negMulLog, ← hpp]
        ring
    have hsplit : ∑ o, pred o * ∑ θ, post o θ * log (post o θ / σ θ) =
        ∑ o, ∑ θ, (-(pred o * negMulLog (post o θ)) - σ θ * q θ o * log (σ θ)) := by
      refine sum_congr rfl fun o _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun θ _ ↦ hterm o θ
    rw [hsplit]
    simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    rw [sum_comm (f := fun o θ ↦ σ θ * q θ o * log (σ θ))]
    have : ∀ θ, ∑ o, σ θ * q θ o * log (σ θ) = -negMulLog (σ θ) := by
      intro θ
      rw [← sum_mul, ← mul_sum, hq1, mul_one, negMulLog]
      ring
    simp_rw [this, sum_neg_distrib]
    ring
  -- The joint entropy computed in the two orders.
  have hjoint : ∑ o, negMulLog (pred o) + ∑ o, pred o * ∑ θ, negMulLog (post o θ) =
      ∑ θ, negMulLog (σ θ) + ∑ θ, σ θ * ∑ o, negMulLog (q θ o) := by
    have h1 : ∑ o, ∑ θ, negMulLog (σ θ * q θ o) =
        ∑ θ, negMulLog (σ θ) + ∑ θ, σ θ * ∑ o, negMulLog (q θ o) := by
      rw [sum_comm]
      simp_rw [negMulLog_mul, sum_add_distrib, ← sum_mul, hq1, one_mul, ← mul_sum]
    have h2 : ∑ o, ∑ θ, negMulLog (σ θ * q θ o) =
        ∑ o, negMulLog (pred o) + ∑ o, pred o * ∑ θ, negMulLog (post o θ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun o _ ↦ ?_
      simp_rw [← hpp, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
      by_cases h : pred o = 0
      · simp [h]
      · rw [hsumpost o h, one_mul]
    rw [← h1, h2]
  -- Concavity of the entropy: the mean posterior entropy is at most the entropy of the belief.
  have hconc : ∑ o, pred o * ∑ θ, negMulLog (post o θ) ≤ ∑ θ, negMulLog (σ θ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun θ _ ↦ ?_
    have hJ := concaveOn_negMulLog.le_map_sum (t := univ) (w := pred) (p := fun o ↦ post o θ)
      (fun o _ ↦ hpred0 o) (sum_finiteEvidence hσ1 hq1) (fun o _ ↦ Set.mem_Ici.2 (hpost0 o θ))
    simp only [smul_eq_mul] at hJ
    rwa [sum_finiteEvidence_mul_finitePosterior hσ0 hq0 hq1 θ] at hJ
  refine ⟨?_, hgain, ?_⟩
  · rw [hgain]
    linarith
  · rw [hgain]
    linarith

/-- **The mean surprise of an observation is the mean information gain about the hypotheses plus
the mean entropy of the noise; the gain is the prior entropy minus the mean entropy of the
posterior, and is nonnegative; the mean surprise is at least any lower bound on the entropy of the
noise under every hypothesis.** Let the hypotheses $\theta$ and the observations $o$ range over
finite sets, let $\rho(\theta) \ge 0$ be weights of sum one, and let $q_\theta$ be a law of the
observations for each $\theta$: $q_\theta(o) \ge 0$ and $\sum_o q_\theta(o) = 1$. These are the
current belief of an agent and the laws of the observation of one action. Write
$\bar q(o) = \sum_\theta \rho(\theta) q_\theta(o)$ for the predictive probability of $o$, and
$\rho^o(\theta) = \rho(\theta) q_\theta(o)/\bar q(o)$ for the posterior after $o$, taken to be $0$
when $\bar q(o) = 0$. Write $H(q) = -\sum_x q(x) \log q(x)$ for the entropy, with natural
logarithms and $0 \log 0 = 0$, and
$$G = \sum_o \bar q(o) \sum_\theta \rho^o(\theta) \log\frac{\rho^o(\theta)}{\rho(\theta)}$$
for the mean information gain, where a term with $\rho^o(\theta) = 0$ counts as $0$; when
$\rho(\theta) = 0$ the posterior $\rho^o(\theta)$ is $0$ too.

1. $H(\bar q) = G + \sum_\theta \rho(\theta) H(q_\theta)$: the mean surprise
  $-\sum_o \bar q(o) \log \bar q(o)$ is the mean gain plus the mean entropy of the noise.
2. $G = H(\rho) - \sum_o \bar q(o) H(\rho^o)$.
3. $G \ge 0$.
4. If $c \le H(q_\theta)$ for every $\theta$, then $c \le H(\bar q)$.

An observation with $\bar q(o) = 0$ contributes nothing to the sums weighted by $\bar q$.

Source: derived here. Background: Y. Burda, H. Edwards, D. Pathak, A. Storkey, T. Darrell and
A. A. Efros, *Large-Scale Study of Curiosity-Driven Learning*, ICLR 2019 (not read; unverified), and
D. Jarrett, C. Tallec, F. Altché, T. Mesnard, R. Munos and M. Valko, *Curiosity in Hindsight:
Intrinsic Exploration in Stochastic Environments*, arXiv:2211.10515, 2022 (not read; unverified). -/
theorem surprise_eq_informationGain_add_noise (ρ : Θ → ℝ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hρ1 : ∑ θ, ρ θ = 1) (q : Θ → O → ℝ) (hq0 : ∀ θ o, 0 ≤ q θ o) (hq1 : ∀ θ, ∑ o, q θ o = 1) :
    let pred : O → ℝ := fun o ↦ finiteEvidence ρ (fun θ ↦ q θ o)
    let post : O → Θ → ℝ := fun o ↦ finitePosterior ρ (fun θ ↦ q θ o)
    let gain : ℝ := ∑ o, pred o * ∑ θ, post o θ * log (post o θ / ρ θ)
    (∑ o, negMulLog (pred o) = gain + ∑ θ, ρ θ * ∑ o, negMulLog (q θ o)) ∧
    gain = ∑ θ, negMulLog (ρ θ) - ∑ o, pred o * ∑ θ, negMulLog (post o θ) ∧
    0 ≤ gain ∧
    ∀ c : ℝ, (∀ θ, c ≤ ∑ o, negMulLog (q θ o)) → c ≤ ∑ o, negMulLog (pred o) := by
  intro pred post gain
  obtain ⟨h1, h2, h3⟩ := step_identities hρ0 hρ1 hq0 hq1
  refine ⟨h1, h2, h3, fun c hc ↦ ?_⟩
  have hnoise : c ≤ ∑ θ, ρ θ * ∑ o, negMulLog (q θ o) := by
    calc c = ∑ θ, ρ θ * c := by rw [← sum_mul, hρ1, one_mul]
      _ ≤ _ := sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hc θ) (hρ0 θ)
  have := h1
  simp only [pred] at this ⊢
  linarith

section History

variable (ρ : Θ → ℝ) (p : Θ → A → O → ℝ) (κ : (t : ℕ) → (Fin t → A × O) → A → ℝ)

-- The likelihood of a history under a hypothesis.
private def lik (n : ℕ) (g : Fin n → A × O) (θ : Θ) : ℝ := ∏ s, p θ (g s).1 (g s).2

-- The product of the policy probabilities of the actions of a history.
private def polW (n : ℕ) (g : Fin n → A × O) : ℝ :=
  ∏ s : Fin n, κ s (Fin.take s s.isLt.le g) (g s).1

-- The probability of a history, averaged over the hypotheses.
private noncomputable def mass (n : ℕ) (g : Fin n → A × O) : ℝ :=
  polW κ n g * finiteEvidence ρ (lik p n g)

variable {ρ p κ}

omit [Fintype Θ] [Fintype A] [Fintype O] in
-- Taking a prefix of a history extended by one more round.
private theorem take_snoc {n m : ℕ} (hm : m ≤ n) (g : Fin n → A × O) (x : A × O) :
    Fin.take m (Nat.le_succ_of_le hm) (Fin.snoc g x : Fin (n + 1) → A × O) = Fin.take m hm g := by
  rw [← Fin.take_init m hm, Fin.init_snoc]

omit [Fintype Θ] [Fintype A] [Fintype O] in
-- The likelihood of a history extended by one more round.
private theorem lik_snoc {n : ℕ} (g : Fin n → A × O) (x : A × O) (θ : Θ) :
    lik p (n + 1) (Fin.snoc g x) θ = lik p n g θ * p θ x.1 x.2 := by
  simp only [lik, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype Θ] [Fintype A] [Fintype O] in
-- The policy weight of a history extended by one more round.
private theorem polW_snoc {n : ℕ} (g : Fin n → A × O) (x : A × O) :
    polW κ (n + 1) (Fin.snoc g x) = polW κ n g * κ n g x.1 := by
  rw [polW, Fin.prod_univ_castSucc, polW]
  congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc]
    exact congrArg (fun v ↦ κ i v (g i).1) (take_snoc i.isLt.le g x)
  · rw [Fin.snoc_last]
    exact congrArg (fun v ↦ κ n v x.1) ((take_snoc le_rfl g x).trans (Fin.take_eq_self g))

omit [Fintype A] [Fintype O] in
-- The posterior after one more round is the Bayes update of the posterior before it.
private theorem posterior_snoc {n : ℕ} (g : Fin n → A × O) (x : A × O)
    (hZ : finiteEvidence ρ (lik p n g) ≠ 0) :
    finitePosterior ρ (lik p (n + 1) (Fin.snoc g x)) =
      finitePosterior (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ x.1 x.2) := by
  rw [finitePosterior_finitePosterior hZ]
  congr 1
  funext θ
  exact lik_snoc g x θ

omit [Fintype A] [Fintype O] in
-- The probability of a history extended by one more round: the policy probability of the action
-- times the predictive probability of the observation under the posterior.
private theorem mass_snoc (hρ0 : ∀ θ, 0 ≤ ρ θ) (hp0 : ∀ θ a o, 0 ≤ p θ a o) {n : ℕ}
    (g : Fin n → A × O) (x : A × O) :
    mass ρ p κ (n + 1) (Fin.snoc g x) = mass ρ p κ n g * κ n g x.1 *
      finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ x.1 x.2) := by
  have hlik : ∀ m (h : Fin m → A × O) θ, 0 ≤ lik p m h θ := fun m h θ ↦
    prod_nonneg fun s _ ↦ hp0 θ _ _
  have hZ1 : finiteEvidence ρ (lik p (n + 1) (Fin.snoc g x)) =
      finiteEvidence ρ (lik p n g) *
        finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ x.1 x.2) := by
    by_cases hZ : finiteEvidence ρ (lik p n g) = 0
    · have h0 : ∀ θ ∈ univ, ρ θ * lik p n g θ = 0 :=
        (sum_eq_zero_iff_of_nonneg fun θ _ ↦ mul_nonneg (hρ0 θ) (hlik n g θ)).1 hZ
      rw [hZ, zero_mul, finiteEvidence]
      refine sum_eq_zero fun θ _ ↦ ?_
      rw [lik_snoc, ← mul_assoc, h0 θ (mem_univ θ), zero_mul]
    · rw [finiteEvidence_finitePosterior, mul_div_cancel₀ _ hZ]
      congr 1
      funext θ
      exact lik_snoc g x θ
  rw [mass, mass, polW_snoc, hZ1]
  ring

-- The predictive probabilities after a history, weighted by the policy, sum to one when the
-- history has positive probability.
private theorem mass_mul_sum (hp1 : ∀ θ a, ∑ o, p θ a o = 1) (hκ1 : ∀ t g, ∑ a, κ t g a = 1) {n : ℕ}
    (g : Fin n → A × O) :
    mass ρ p κ n g * ∑ a, κ n g a *
      ∑ o, finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ a o) =
        mass ρ p κ n g := by
  by_cases hZ : finiteEvidence ρ (lik p n g) = 0
  · simp [mass, hZ]
  · have h1 : ∀ a, ∑ o, finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ a o) = 1 :=
      fun a ↦ sum_finiteEvidence (sum_finitePosterior hZ) (fun θ ↦ hp1 θ a)
    simp_rw [h1, mul_one, hκ1, mul_one]

-- An average over the histories of `n + 1` rounds, split along the last round.
private theorem sum_mass_succ (hρ0 : ∀ θ, 0 ≤ ρ θ) (hp0 : ∀ θ a o, 0 ≤ p θ a o) {n : ℕ}
    (φ : (Fin (n + 1) → A × O) → ℝ) :
    ∑ h, mass ρ p κ (n + 1) h * φ h = ∑ g : Fin n → A × O, mass ρ p κ n g * ∑ a, κ n g a *
      ∑ o, finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ a o) *
        φ (Fin.snoc g (a, o)) := by
  rw [Cslib.MachineLearning.GraphicalModels.sum_snoc]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [mass_snoc hρ0 hp0, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun o _ ↦ ?_
  ring

-- The average of a function of a prefix of the history is its average over the histories of the
-- length of the prefix.
private theorem sum_mass_take (hρ0 : ∀ θ, 0 ≤ ρ θ) (hp0 : ∀ θ a o, 0 ≤ p θ a o)
    (hp1 : ∀ θ a, ∑ o, p θ a o = 1) (hκ1 : ∀ t g, ∑ a, κ t g a = 1) {m : ℕ}
    (φ : (Fin m → A × O) → ℝ) :
    ∀ n (hmn : m ≤ n), ∑ h, mass ρ p κ n h * φ (Fin.take m hmn h) =
      ∑ g, mass ρ p κ m g * φ g := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp_rw [Fin.take_eq_self]
  | succ n hmn ih =>
    rw [sum_mass_succ hρ0 hp0, ← ih]
    refine sum_congr rfl fun g _ ↦ ?_
    simp_rw [take_snoc hmn]
    have hsum : ∑ a, κ n g a * ∑ o, finiteEvidence (finitePosterior ρ (lik p n g))
        (fun θ ↦ p θ a o) * φ (Fin.take m hmn g) = (∑ a, κ n g a *
          ∑ o, finiteEvidence (finitePosterior ρ (lik p n g)) (fun θ ↦ p θ a o)) *
            φ (Fin.take m hmn g) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_mul, mul_assoc]
    rw [hsum, ← mul_assoc, mass_mul_sum hp1 hκ1 g]

-- An average under the joint law of the hypothesis and the history of a function of the first
-- `t + 1` rounds, split along round `t`.
private theorem expect_round (hρ0 : ∀ θ, 0 ≤ ρ θ) (hp0 : ∀ θ a o, 0 ≤ p θ a o)
    (hp1 : ∀ θ a, ∑ o, p θ a o = 1) (hκ1 : ∀ t g, ∑ a, κ t g a = 1) {T t : ℕ} (ht : t + 1 ≤ T)
    (φ : (Fin (t + 1) → A × O) → ℝ) :
    ∑ θ, ∑ h : Fin T → A × O, (ρ θ * ∏ s : Fin T, κ s (Fin.take s s.isLt.le h) (h s).1 *
      p θ (h s).1 (h s).2) * φ (Fin.take (t + 1) ht h) =
    ∑ g : Fin t → A × O, mass ρ p κ t g * ∑ a, κ t g a *
      ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        φ (Fin.snoc g (a, o)) := by
  rw [sum_comm]
  have hA : ∀ h : Fin T → A × O, ∑ θ, (ρ θ * ∏ s : Fin T, κ s (Fin.take s s.isLt.le h) (h s).1 *
      p θ (h s).1 (h s).2) * φ (Fin.take (t + 1) ht h) =
        mass ρ p κ T h * φ (Fin.take (t + 1) ht h) := by
    intro h
    rw [← sum_mul, mass, polW, finiteEvidence, mul_sum]
    congr 1
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [prod_mul_distrib, lik]
    ring
  simp_rw [hA]
  rw [sum_mass_take hρ0 hp0 hp1 hκ1 φ T ht, sum_mass_succ hρ0 hp0]

omit [Fintype A] in
-- The one-step theorem at the posterior after a history `g` of positive probability, for the
-- action `a` of the next round.
private theorem round_step (hρ0 : ∀ θ, 0 ≤ ρ θ) (hp0 : ∀ θ a o, 0 ≤ p θ a o)
    (hp1 : ∀ θ a, ∑ o, p θ a o = 1) {t : ℕ} (g : Fin t → A × O)
    (hZ : finiteEvidence ρ (lik p t g) ≠ 0) (a : A) :
    (∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        -log (finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o)) =
      (∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        ∑ θ, finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ *
          log (finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ /
            finitePosterior ρ (lik p t g) θ)) +
      ∑ θ, finitePosterior ρ (lik p t g) θ * ∑ o, negMulLog (p θ a o)) ∧
    (∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        ∑ θ, finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ *
          log (finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ /
            finitePosterior ρ (lik p t g) θ)) =
      ∑ θ, negMulLog (finitePosterior ρ (lik p t g) θ) -
        ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
          ∑ θ, negMulLog (finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ) ∧
    0 ≤ ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        ∑ θ, finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ *
          log (finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ /
            finitePosterior ρ (lik p t g) θ) ∧
    ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        (∑ θ, finitePosterior ρ (lik p t g) θ * ∑ o, negMulLog (p θ a o)) =
      ∑ θ, finitePosterior ρ (lik p t g) θ * ∑ o, negMulLog (p θ a o) := by
  have hlik : ∀ θ, 0 ≤ lik p t g θ := fun θ ↦ prod_nonneg fun s _ ↦ hp0 θ _ _
  have hσ0 : ∀ θ, 0 ≤ finitePosterior ρ (lik p t g) θ := finitePosterior_nonneg hρ0 hlik
  have hσ1 : ∑ θ, finitePosterior ρ (lik p t g) θ = 1 := sum_finitePosterior hZ
  simp_rw [posterior_snoc g _ hZ]
  obtain ⟨h1, h2, h3⟩ := step_identities hσ0 hσ1 (q := fun θ o ↦ p θ a o) (fun θ o ↦ hp0 θ a o)
    (fun θ ↦ hp1 θ a)
  have hneg : ∀ x : ℝ, x * -log x = negMulLog x := fun x ↦ by rw [negMulLog]; ring
  simp_rw [hneg]
  refine ⟨h1, h2, h3, ?_⟩
  rw [← sum_mul, sum_finiteEvidence hσ1 (q := fun θ o ↦ p θ a o) (fun θ ↦ hp1 θ a), one_mul]

end History

open scoped Classical in
/-- **For every policy, the information gains over $T$ rounds add up on average to the entropy of
the prior minus the mean entropy of the last posterior, at most $\log N$ for $N$ hypotheses, while
the surprises add up on average to the gains plus the entropies of the noise, hence to at least
$h$ times the mean number of plays of an action whose noise has entropy at least $h$ under every
hypothesis.** Let the hypotheses $\theta$, the actions $a$ and the observations $o$ range over
finite sets, with $N$ hypotheses. Let $\rho(\theta) \ge 0$ be prior weights of sum one and
$p_\theta(\cdot \mid a)$ a law of the observations for each hypothesis and action. The rounds are
$t = 0, 1, \dots, T - 1$, for a natural number $T$. A history is a sequence
$h = ((a_0, o_0), \dots, (a_{T-1}, o_{T-1}))$ and $h_{<t}$ is its first $t$ pairs. A policy gives,
for each $t$ and each past $h_{<t}$, a law $\pi_t(\cdot \mid h_{<t})$ on the actions: it may be
random and depend on the past. The hypothesis and the history have the joint law
$$P(\theta, h) = \rho(\theta) \prod_{t < T} \pi_t(a_t \mid h_{<t})\, p_\theta(o_t \mid a_t),$$
and $\mathbb{E}$ is the expectation under it. After the first $t$ rounds the posterior is
$\rho_t(\theta) = \rho(\theta) L_t(\theta) / \sum_{\theta'} \rho(\theta') L_t(\theta')$ with
$L_t(\theta) = \prod_{s < t} p_\theta(o_s \mid a_s)$, taken to be $0$ when the denominator is $0$,
which happens only on histories of probability $0$. Let
$\bar p_t(o \mid a) = \sum_\theta \rho_t(\theta) p_\theta(o \mid a)$ be the predictive law. In
round $t$:

- the information gain is $G_t = \sum_\theta \rho_{t+1}(\theta)
  \log(\rho_{t+1}(\theta)/\rho_t(\theta))$, where a term with $\rho_{t+1}(\theta) = 0$ counts as
  $0$;
- the surprise is $S_t = -\log \bar p_t(o_t \mid a_t)$, where $\log 0$, which can occur only on
  histories of probability $0$, is read as $0$;
- the entropy of the noise is $\nu_t = \sum_\theta \rho_t(\theta) H(p_\theta(\cdot \mid a_t))$.

Here $H(q) = -\sum_x q(x) \log q(x)$, with natural logarithms and $0 \log 0 = 0$.

1. $\mathbb{E}\sum_{t < T} G_t = H(\rho) - \mathbb{E}\, H(\rho_T)$.
2. $\mathbb{E}\sum_{t < T} G_t \le H(\rho)$.
3. $H(\rho) \le \log N$.
4. $\mathbb{E}\sum_{t < T} S_t = \mathbb{E}\sum_{t < T} G_t + \mathbb{E}\sum_{t < T} \nu_t$.
5. For an action $a^\circ$ and a real number $h$ with $h \le H(p_\theta(\cdot \mid a^\circ))$ for
  every $\theta$: $\mathbb{E}\sum_{t < T} S_t \ge h\, \mathbb{E}\, \#\{t < T : a_t = a^\circ\}$.

For $T = 0$ the sums are empty and item 1 reads $0 = H(\rho) - H(\rho)$.

Source: derived here. Background: Y. Burda, H. Edwards, D. Pathak, A. Storkey, T. Darrell and
A. A. Efros, *Large-Scale Study of Curiosity-Driven Learning*, ICLR 2019 (not read; unverified), and
D. Jarrett, C. Tallec, F. Altché, T. Mesnard, R. Munos and M. Valko, *Curiosity in Hindsight:
Intrinsic Exploration in Stochastic Environments*, arXiv:2211.10515, 2022 (not read; unverified). -/
theorem expected_sum_informationGain (ρ : Θ → ℝ) (hρ0 : ∀ θ, 0 ≤ ρ θ) (hρ1 : ∑ θ, ρ θ = 1)
    (p : Θ → A → O → ℝ) (hp0 : ∀ θ a o, 0 ≤ p θ a o) (hp1 : ∀ θ a, ∑ o, p θ a o = 1)
    (κ : (t : ℕ) → (Fin t → A × O) → A → ℝ) (hκ0 : ∀ t g a, 0 ≤ κ t g a)
    (hκ1 : ∀ t g, ∑ a, κ t g a = 1) (T : ℕ) :
    let post : (n : ℕ) → (Fin n → A × O) → Θ → ℝ := fun _ g ↦
      finitePosterior ρ (fun θ ↦ ∏ s, p θ (g s).1 (g s).2)
    let P : Θ → (Fin T → A × O) → ℝ := fun θ h ↦
      ρ θ * ∏ t : Fin T, κ t (Fin.take t t.isLt.le h) (h t).1 * p θ (h t).1 (h t).2
    let gain : (Fin T → A × O) → Fin T → ℝ := fun h t ↦
      ∑ θ, post ((t : ℕ) + 1) (Fin.take ((t : ℕ) + 1) t.isLt h) θ *
        log (post ((t : ℕ) + 1) (Fin.take ((t : ℕ) + 1) t.isLt h) θ /
          post t (Fin.take t t.isLt.le h) θ)
    let surprise : (Fin T → A × O) → Fin T → ℝ := fun h t ↦
      -log (finiteEvidence (post t (Fin.take t t.isLt.le h)) (fun θ ↦ p θ (h t).1 (h t).2))
    let noise : (Fin T → A × O) → Fin T → ℝ := fun h t ↦
      ∑ θ, post t (Fin.take t t.isLt.le h) θ * ∑ o, negMulLog (p θ (h t).1 o)
    let E : ((Fin T → A × O) → ℝ) → ℝ := fun F ↦ ∑ θ, ∑ h, P θ h * F h
    E (fun h ↦ ∑ t, gain h t) = ∑ θ, negMulLog (ρ θ) - E (fun h ↦ ∑ θ, negMulLog (post T h θ)) ∧
    E (fun h ↦ ∑ t, gain h t) ≤ ∑ θ, negMulLog (ρ θ) ∧
    ∑ θ, negMulLog (ρ θ) ≤ log (Fintype.card Θ) ∧
    E (fun h ↦ ∑ t, surprise h t) = E (fun h ↦ ∑ t, gain h t) + E (fun h ↦ ∑ t, noise h t) ∧
    ∀ (a₀ : A) (c : ℝ), (∀ θ, c ≤ ∑ o, negMulLog (p θ a₀ o)) →
      c * E (fun h ↦ (univ.filter fun t ↦ (h t).1 = a₀).card) ≤ E (fun h ↦ ∑ t, surprise h t) := by
  intro post P gain surprise noise E
  have hlik : ∀ n (g : Fin n → A × O) θ, 0 ≤ lik p n g θ := fun n g θ ↦
    prod_nonneg fun s _ ↦ hp0 θ _ _
  have hmass0 : ∀ n (g : Fin n → A × O), 0 ≤ mass ρ p κ n g := fun n g ↦
    mul_nonneg (prod_nonneg fun s _ ↦ hκ0 _ _ _) (finiteEvidence_nonneg hρ0 (hlik n g))
  have hZ : ∀ n (g : Fin n → A × O), mass ρ p κ n g ≠ 0 → finiteEvidence ρ (lik p n g) ≠ 0 :=
    fun n g h hZ ↦ h (by rw [mass, hZ, mul_zero])
  -- The entropy of a posterior is nonnegative.
  have hH0 : ∀ n (g : Fin n → A × O), 0 ≤ ∑ θ, negMulLog (finitePosterior ρ (lik p n g) θ) := by
    intro n g
    refine sum_nonneg fun θ _ ↦ negMulLog_nonneg (finitePosterior_nonneg hρ0 (hlik n g) θ) ?_
    by_cases h : finiteEvidence ρ (lik p n g) = 0
    · rw [finitePosterior_eq_zero_of_finiteEvidence_eq_zero h]
      exact zero_le_one
    · rw [← sum_finitePosterior h]
      exact single_le_sum (fun θ _ ↦ finitePosterior_nonneg hρ0 (hlik n g) θ) (mem_univ θ)
  -- The mean entropy of the posterior after `n` rounds.
  let D : ℕ → ℝ := fun n ↦
    ∑ g : Fin n → A × O, mass ρ p κ n g * ∑ θ, negMulLog (finitePosterior ρ (lik p n g) θ)
  -- Linearity of the average.
  have hlin : ∀ F : (Fin T → A × O) → Fin T → ℝ,
      E (fun h ↦ ∑ t, F h t) = ∑ t, E (fun h ↦ F h t) := by
    intro F
    simp only [E, mul_sum]
    calc ∑ θ, ∑ h, ∑ t, P θ h * F h t = ∑ θ, ∑ t, ∑ h, P θ h * F h t :=
          sum_congr rfl fun θ _ ↦ sum_comm
      _ = ∑ t, ∑ θ, ∑ h, P θ h * F h t := sum_comm
  -- Averages of functions of the first `t + 1` rounds.
  have hround : ∀ (t : Fin T) (φ : (Fin ((t : ℕ) + 1) → A × O) → ℝ),
      E (fun h ↦ φ (Fin.take ((t : ℕ) + 1) t.isLt h)) =
        ∑ g : Fin t → A × O, mass ρ p κ t g * ∑ a, κ t g a *
          ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
            φ (Fin.snoc g (a, o)) := fun t φ ↦ expect_round hρ0 hp0 hp1 hκ1 t.isLt φ
  -- The prefix of length `t` is the first part of the prefix of length `t + 1`.
  have hinit : ∀ (t : Fin T) (h : Fin T → A × O),
      Fin.take t t.isLt.le h = Fin.init (Fin.take ((t : ℕ) + 1) t.isLt h) := fun t h ↦ by
    rw [← Fin.take_eq_init, Fin.take_take]
  have hlast : ∀ (t : Fin T) (h : Fin T → A × O),
      h t = Fin.take ((t : ℕ) + 1) t.isLt h (Fin.last t) := fun t h ↦ by
    rw [Fin.take_apply]
    congr 1
  -- Each round, written through the first `t + 1` rounds.
  have hgain : ∀ t : Fin T, E (fun h ↦ gain h t) = ∑ g : Fin t → A × O, mass ρ p κ t g *
      ∑ a, κ t g a * ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
        ∑ θ, finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ *
          log (finitePosterior ρ (lik p (t + 1) (Fin.snoc g (a, o))) θ /
            finitePosterior ρ (lik p t g) θ) := by
    intro t
    have := hround t fun g' ↦ ∑ θ, finitePosterior ρ (lik p ((t : ℕ) + 1) g') θ *
      log (finitePosterior ρ (lik p ((t : ℕ) + 1) g') θ /
        finitePosterior ρ (lik p t (Fin.init g')) θ)
    simp only [Fin.init_snoc] at this
    rw [← this]
    simp only [E, gain, post, hinit t]
    rfl
  have hsurprise : ∀ t : Fin T, E (fun h ↦ surprise h t) = ∑ g : Fin t → A × O,
      mass ρ p κ t g * ∑ a, κ t g a *
        ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
          -log (finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o)) := by
    intro t
    have := hround t fun g' ↦ -log (finiteEvidence (finitePosterior ρ (lik p t (Fin.init g')))
      (fun θ ↦ p θ (g' (Fin.last t)).1 (g' (Fin.last t)).2))
    simp only [Fin.init_snoc, Fin.snoc_last] at this
    rw [← this]
    simp only [E, surprise, post, hinit t, hlast t]
    rfl
  have hnoise : ∀ t : Fin T, E (fun h ↦ noise h t) = ∑ g : Fin t → A × O,
      mass ρ p κ t g * ∑ a, κ t g a *
        ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
          ∑ θ, finitePosterior ρ (lik p t g) θ * ∑ o, negMulLog (p θ a o) := by
    intro t
    have := hround t fun g' ↦ ∑ θ, finitePosterior ρ (lik p t (Fin.init g')) θ *
      ∑ o, negMulLog (p θ (g' (Fin.last t)).1 o)
    simp only [Fin.init_snoc, Fin.snoc_last] at this
    rw [← this]
    simp only [E, noise, post, hinit t, hlast t]
    rfl
  have hcount : ∀ (a₀ : A) (t : Fin T), E (fun h ↦ if (h t).1 = a₀ then (1 : ℝ) else 0) =
      ∑ g : Fin t → A × O, mass ρ p κ t g * ∑ a, κ t g a *
        ∑ o, finiteEvidence (finitePosterior ρ (lik p t g)) (fun θ ↦ p θ a o) *
          if a = a₀ then (1 : ℝ) else 0 := by
    intro a₀ t
    have := hround t fun g' ↦ if (g' (Fin.last t)).1 = a₀ then (1 : ℝ) else 0
    simp only [Fin.snoc_last] at this
    rw [← this]
    simp only [E, hlast t]
  -- Each round: the gain is the decrease of the mean entropy of the posterior.
  have hGt : ∀ t : Fin T, E (fun h ↦ gain h t) = D t - D ((t : ℕ) + 1) := by
    intro t
    rw [hgain t]
    simp only [D]
    rw [sum_mass_succ hρ0 hp0 (n := t)
      (fun g' ↦ ∑ θ, negMulLog (finitePosterior ρ (lik p ((t : ℕ) + 1) g') θ)),
      ← sum_sub_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    by_cases hm : mass ρ p κ t g = 0
    · simp [hm]
    · rw [← mul_sub]
      congr 1
      have h2 := fun a ↦ (round_step hρ0 hp0 hp1 g (hZ t g hm) a).2.1
      simp_rw [h2, mul_sub, sum_sub_distrib, ← sum_mul, hκ1, one_mul]
  have hGt0 : ∀ t : Fin T, 0 ≤ E (fun h ↦ gain h t) := by
    intro t
    rw [hgain t]
    refine sum_nonneg fun g _ ↦ ?_
    by_cases hm : mass ρ p κ t g = 0
    · simp [hm]
    · exact mul_nonneg (hmass0 t g) (sum_nonneg fun a _ ↦ mul_nonneg (hκ0 _ _ _)
        (round_step hρ0 hp0 hp1 g (hZ t g hm) a).2.2.1)
  -- Each round: the surprise is the gain plus the noise.
  have hSt : ∀ t : Fin T,
      E (fun h ↦ surprise h t) = E (fun h ↦ gain h t) + E (fun h ↦ noise h t) := by
    intro t
    rw [hsurprise t, hgain t, hnoise t, ← sum_add_distrib]
    refine sum_congr rfl fun g _ ↦ ?_
    by_cases hm : mass ρ p κ t g = 0
    · simp [hm]
    · rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      obtain ⟨h1, -, -, h4⟩ := round_step hρ0 hp0 hp1 g (hZ t g hm) a
      rw [← mul_add, h1, h4]
  -- The entropy of the observations of an action is nonnegative.
  have hHp : ∀ θ a, 0 ≤ ∑ o, negMulLog (p θ a o) := fun θ a ↦
    sum_nonneg fun o _ ↦ negMulLog_nonneg (hp0 θ a o)
      ((single_le_sum (fun o' _ ↦ hp0 θ a o') (mem_univ o)).trans_eq (hp1 θ a))
  -- The mean entropy of the posterior at the start and at the end.
  have hD0 : D 0 = ∑ θ, negMulLog (ρ θ) := by
    have h1 : finiteEvidence ρ (lik p 0 Fin.elim0) = 1 := by
      simp [finiteEvidence, lik, hρ1]
    have hpost : finitePosterior ρ (lik p 0 Fin.elim0) = ρ := by
      funext θ
      simp [finitePosterior, h1, lik]
    simp only [D, Fintype.sum_unique]
    rw [show (default : Fin 0 → A × O) = Fin.elim0 from Subsingleton.elim _ _, hpost, mass, h1,
      polW]
    simp
  have hDT : E (fun h ↦ ∑ θ, negMulLog (post T h θ)) = D T := by
    simp only [E, D]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    have hP : ∑ θ, P θ h = mass ρ p κ T h := by
      rw [mass, polW, finiteEvidence, mul_sum]
      refine sum_congr rfl fun θ _ ↦ ?_
      simp only [P]
      rw [prod_mul_distrib, lik]
      ring
    rw [← hP, sum_mul]
    rfl
  have hDT0 : 0 ≤ D T := sum_nonneg fun g _ ↦ mul_nonneg (hmass0 T g) (hH0 T g)
  -- The sum of the gains.
  have hsumG : E (fun h ↦ ∑ t, gain h t) = ∑ θ, negMulLog (ρ θ) - D T := by
    rw [hlin]
    simp_rw [hGt]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ D i - D (i + 1)) T, sum_range_sub', hD0]
  refine ⟨by rw [hsumG, hDT], by rw [hsumG]; linarith, ?_, ?_, ?_⟩
  · have := MathlibExt.Dynamics.KolmogorovSinaiWanted.sum_negMulLog_le_log_card univ ρ
      (fun θ _ ↦ hρ0 θ)
    rwa [hρ1, negMulLog_one, zero_add, one_mul, card_univ] at this
  · rw [hlin, hlin, hlin, ← sum_add_distrib]
    exact sum_congr rfl fun t _ ↦ hSt t
  · intro a₀ c hc
    have hcard : E (fun h ↦ ((univ.filter fun t ↦ (h t).1 = a₀).card : ℝ)) =
        ∑ t, E (fun h ↦ if (h t).1 = a₀ then (1 : ℝ) else 0) := by
      rw [← hlin]
      simp only [natCast_card_filter]
    rw [hcard, hlin, mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    rw [hSt t, hcount a₀ t, hnoise t, mul_sum]
    refine le_add_of_nonneg_of_le (hGt0 t) (sum_le_sum fun g _ ↦ ?_)
    by_cases hm : mass ρ p κ t g = 0
    · simp [hm]
    have hσ1 := sum_finitePosterior (hZ t g hm)
    have hσ0 := finitePosterior_nonneg hρ0 (hlik t g)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hmass0 t g)
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    obtain ⟨-, -, -, h4⟩ := round_step hρ0 hp0 hp1 g (hZ t g hm) a
    rw [h4, ← sum_mul, sum_finiteEvidence hσ1 (q := fun θ o ↦ p θ a o) (fun θ ↦ hp1 θ a),
      one_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hκ0 _ _ _)
    split_ifs with ha
    · subst ha
      calc c * 1 = ∑ θ, finitePosterior ρ (lik p t g) θ * c := by rw [← sum_mul, hσ1]; ring
        _ ≤ _ := sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (hc θ) (hσ0 θ)
    · rw [mul_zero]
      exact sum_nonneg fun θ _ ↦ mul_nonneg (hσ0 θ) (hHp θ a)

/-- **In front of a fair coin the mean surprise stays $\log 2$ and the mean gain $0$ for every
belief; looking at the hypothesis once brings on average its whole entropy, as surprise and as
gain, and nothing afterwards.** The hypothesis is a hidden bit
$\theta \in \{\mathrm{false}, \mathrm{true}\}$ and the observations are bits. There are two
actions: the coin, whose observation is either bit with probability $1/2$ whatever $\theta$, and
the look, whose observation is $\theta$. For a belief $\sigma$ (weights $\sigma(\theta) \ge 0$ of
sum one) and an action whose observation has the law $q_\theta$ under $\theta$, the predictive
probability of $o$ is $\bar q(o) = \sum_\theta \sigma(\theta) q_\theta(o)$ and the posterior after
$o$ is $\sigma^o(\theta) = \sigma(\theta) q_\theta(o)/\bar q(o)$, taken to be $0$ when
$\bar q(o) = 0$. The mean surprise is $-\sum_o \bar q(o) \log \bar q(o)$ and the mean information
gain is $\sum_o \bar q(o) \sum_\theta \sigma^o(\theta) \log(\sigma^o(\theta)/\sigma(\theta))$, with
natural logarithms, $0 \log 0 = 0$, and terms with $\sigma^o(\theta) = 0$ counted as $0$. Let
$\delta_b$ be the point mass at the bit $b$. For every belief $\rho$:

1. the coin has mean surprise $\log 2$ and mean gain $0$;
2. the look has mean surprise and mean gain both equal to $H(\rho) =
  -\sum_\theta \rho(\theta) \log \rho(\theta)$;
3. after a look that sees $o$ with positive predictive probability, the posterior is $\delta_o$;
4. for every bit $b$, the look has mean surprise $0$ and mean gain $0$ under $\delta_b$, and after
  every observation of positive predictive probability, of either action, the posterior of
  $\delta_b$ is $\delta_b$.

Source: derived here. Background: Y. Burda, H. Edwards, D. Pathak, A. Storkey, T. Darrell and
A. A. Efros, *Large-Scale Study of Curiosity-Driven Learning*, ICLR 2019 (not read; unverified), and
D. Jarrett, C. Tallec, F. Altché, T. Mesnard, R. Munos and M. Valko, *Curiosity in Hindsight:
Intrinsic Exploration in Stochastic Environments*, arXiv:2211.10515, 2022 (not read; unverified). -/
theorem coin_and_look (ρ : Bool → ℝ) (hρ0 : ∀ θ, 0 ≤ ρ θ) (hρ1 : ∑ θ, ρ θ = 1) :
    let p : Bool → Bool → Bool → ℝ := fun θ a o ↦
      if a then (if o = θ then 1 else 0) else 1 / 2
    let surprise : (Bool → ℝ) → Bool → ℝ := fun σ a ↦
      ∑ o, negMulLog (finiteEvidence σ (fun θ ↦ p θ a o))
    let gain : (Bool → ℝ) → Bool → ℝ := fun σ a ↦
      ∑ o, finiteEvidence σ (fun θ ↦ p θ a o) *
        ∑ θ, finitePosterior σ (fun θ ↦ p θ a o) θ *
          log (finitePosterior σ (fun θ ↦ p θ a o) θ / σ θ)
    let δ : Bool → Bool → ℝ := fun b θ ↦ if θ = b then 1 else 0
    (surprise ρ false = log 2 ∧ gain ρ false = 0) ∧
    (surprise ρ true = ∑ θ, negMulLog (ρ θ) ∧ gain ρ true = ∑ θ, negMulLog (ρ θ)) ∧
    (∀ o, finiteEvidence ρ (fun θ ↦ p θ true o) ≠ 0 →
      finitePosterior ρ (fun θ ↦ p θ true o) = δ o) ∧
    ∀ b, surprise (δ b) true = 0 ∧ gain (δ b) true = 0 ∧
      ∀ a o, finiteEvidence (δ b) (fun θ ↦ p θ a o) ≠ 0 →
        finitePosterior (δ b) (fun θ ↦ p θ a o) = δ b := by
  intro p surprise gain δ
  have hp0 : ∀ θ a o, 0 ≤ p θ a o := by
    intro θ a o
    simp only [p]
    split_ifs <;> norm_num
  have hp1 : ∀ θ a, ∑ o, p θ a o = 1 := by
    intro θ a
    cases a <;> cases θ <;> simp [p]
  have hδ0 : ∀ b θ, 0 ≤ δ b θ := by
    intro b θ
    simp only [δ]
    split_ifs <;> norm_num
  have hδ1 : ∀ b, ∑ θ, δ b θ = 1 := by
    intro b
    cases b <;> simp [δ]
  -- The two actions, for every belief.
  have key : ∀ σ : Bool → ℝ, (∀ θ, 0 ≤ σ θ) → ∑ θ, σ θ = 1 →
      (surprise σ false = log 2 ∧ gain σ false = 0) ∧
        (surprise σ true = ∑ θ, negMulLog (σ θ) ∧ gain σ true = ∑ θ, negMulLog (σ θ)) := by
    intro σ hσ0 hσ1
    have hc := (step_identities hσ0 hσ1 (q := fun θ o ↦ p θ false o)
      (fun θ o ↦ hp0 θ false o) (fun θ ↦ hp1 θ false)).1
    have hl := (step_identities hσ0 hσ1 (q := fun θ o ↦ p θ true o)
      (fun θ o ↦ hp0 θ true o) (fun θ ↦ hp1 θ true)).1
    beta_reduce at hc hl
    have hpredc : ∀ o, finiteEvidence σ (fun θ ↦ p θ false o) = 1 / 2 := by
      intro o
      simp only [finiteEvidence, p, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_mul, hσ1, one_mul]
    have hpredl : ∀ o, finiteEvidence σ (fun θ ↦ p θ true o) = σ o := by
      intro o
      cases o <;> simp [finiteEvidence, p]
    have hlog : negMulLog (1 / 2 : ℝ) + negMulLog (1 / 2) = log 2 := by
      rw [negMulLog, one_div, log_inv]
      ring
    have hsc : surprise σ false = log 2 := by
      simp only [surprise, hpredc, Fintype.sum_bool]
      exact hlog
    have hsl : surprise σ true = ∑ θ, negMulLog (σ θ) := by
      simp only [surprise, hpredl]
    have hnc : ∑ θ, σ θ * ∑ o, negMulLog (p θ false o) = log 2 := by
      simp only [p, Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, hlog]
      rw [Fintype.sum_bool] at hσ1
      rw [← add_mul, hσ1, one_mul]
    have hnl : ∑ θ, σ θ * ∑ o, negMulLog (p θ true o) = 0 := by
      refine sum_eq_zero fun θ _ ↦ ?_
      cases θ <;> simp [p]
    refine ⟨⟨hsc, ?_⟩, hsl, ?_⟩
    · have : surprise σ false = gain σ false + log 2 := by
        simp only [surprise, gain]
        rw [hc, hnc]
      linarith
    · have : surprise σ true = gain σ true + 0 := by
        simp only [surprise, gain]
        rw [hl, hnl]
      linarith
  -- The posterior of a point mass after an observation of positive probability.
  have hδpost : ∀ b (L : Bool → ℝ), finiteEvidence (δ b) L ≠ 0 → finitePosterior (δ b) L = δ b := by
    intro b L hL
    have hE : finiteEvidence (δ b) L = L b := by
      cases b <;> simp [finiteEvidence, δ]
    funext θ
    rw [hE] at hL
    simp only [finitePosterior, finiteEvidence] at *
    by_cases hθ : θ = b
    · subst hθ
      cases θ <;> simp_all [δ]
    · cases θ <;> cases b <;> simp_all [δ]
  refine ⟨(key ρ hρ0 hρ1).1, (key ρ hρ0 hρ1).2, ?_, fun b ↦ ?_⟩
  · intro o ho
    have hE : finiteEvidence ρ (fun θ ↦ p θ true o) = ρ o := by
      cases o <;> simp [finiteEvidence, p]
    funext θ
    rw [hE] at ho
    simp only [finitePosterior]
    rw [hE]
    simp only [p, δ, ↓reduceIte]
    by_cases hθ : θ = o
    · subst hθ
      simp [ho]
    · simp [hθ, Ne.symm hθ]
  · have hHδ : ∑ θ, negMulLog (δ b θ) = 0 := by
      cases b <;> simp [δ]
    obtain ⟨-, h2, h3⟩ := key (δ b) (hδ0 b) (hδ1 b)
    exact ⟨h2.trans hHδ, h3.trans hHδ, fun a o h ↦ hδpost b _ h⟩

end CSLibExt.MachineLearning.SurpriseAndInformationGain
