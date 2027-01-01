/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import CSLibExt.MachineLearning.HedgeTuning
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Imitation with online learning on the policy's own states

A policy that imitates an expert is judged on the states that it visits itself, which can differ
from the states that the expert visits. This file bounds the loss of imitation by the disagreement
with the expert on the policy's own states, and shows that, for a learner that is trained, round
after round, on the states visited by its own past policies with an online algorithm of regret $R$
over $n$ rounds, one of its policies satisfies this bound with the disagreement replaced by the
average disagreement of the best policy of the class plus $R/n$. A disagreement measured on the
expert's states can cost much more.

## Results

* `value_sub_le_of_regret`: with $u$ a bound on the spread of the expert's action values,
  $V^{\pi_E}(s_0) - V^\pi(s_0) \le \frac{u}{1 - \gamma} L_\pi(\pi)$, where $L_\rho(\pi)$ is the
  total variation disagreement of $\pi$ with the expert $\pi_E$ under the discounted occupancy
  of $\rho$. A learner whose regret against the losses $L_{\rho_i}$ is $R$ has a policy within
  $\frac{u}{1 - \gamma}(\varepsilon + R/n)$ of the expert, where $\varepsilon$ is the average loss
  of the best policy of the class. For Hedge over a class of $N \ge 1$ policies with the tuned
  learning rate, $R/n \le \sqrt{\log N / (2n)}$.
* `exists_compounding_error`: for $0 < \gamma < 1$ and $0 \le \varepsilon \le 1$, a disagreement
  $\varepsilon$ on the expert's states can cost $\gamma\varepsilon / ((1 - \gamma)(1 - \gamma +
  \gamma\varepsilon))$, at least $\gamma\varepsilon / (2(1 - \gamma)^2)$ when $\gamma\varepsilon \le
  1 - \gamma$, in a process where the action values of the expert differ by at most $\gamma$. There
  the first theorem, with $u = \gamma$, bounds the cost of a disagreement $\varepsilon$ on the
  policy's own states by $\gamma \varepsilon / (1 - \gamma)$.

## Implementation notes

The setting is a finite discounted MDP with stationary stochastic policies
(`Simplex.StochasticPolicy`). The occupancy $d^\rho$ is `Simplex.occupancy`, the total variation
distance of two action laws is `MathlibExt.Probability.MarkovMixing.tvDist`, and the disagreement
$L_\rho(\pi)$ is `disagreement hM hγ0 hγ1 πE s₀ ρ π`. The learner with Hedge plays in round $i$
the mixture `daggerPolicy hM hγ0 hγ1 πE s₀ pol η i` of the class `pol` with the distribution of
the Hedge algorithm (`Hedge.weights`, normalized) on the rounds before $i$; the losses of round
$i$ are the disagreements of the policies of the class on the states visited by that mixture.
The losses and the occupancies are exact: no sampling is modelled.

Proof ideas. The performance difference lemma writes $V^\pi(s_0) - V^{\pi_E}(s_0)$ as $\frac{1}{1 -
\gamma} \sum_s d^\pi(s) \sum_a \pi(a \mid s) A^{\pi_E}(s, a)$, and $-\sum_a \pi(a \mid s)
A^{\pi_E}(s, a) = \sum_a (\pi_E(a \mid s) - \pi(a \mid s)) Q^{\pi_E}(s, a)$ is at most $u$ times the
total variation distance. The policy of smallest own loss among $\rho_0, \dots, \rho_{n-1}$ is at
most their average. For Hedge, the total variation distance is convex, so the loss of the mixture is
at most the mean loss under the Hedge distribution, and the Hoeffding bound for Hedge gives $R \le
\log N / \eta + \eta n / 8$. In the example of the second theorem, the good state $\top$ has reward
$1$ and the bad state $\bot$ reward $0$; in both states the action `true` leads to $\top$ and the
action `false` to $\bot$. The expert plays `true` in both states, so it never visits $\bot$; the
policy plays `false` with probability $\varepsilon$ at $\top$ and with probability $1$ at $\bot$,
from which it never recovers. The action values of the expert at a state differ by $\gamma
(V^{\pi_E}(\top) - V^{\pi_E}(\bot)) = \gamma$.

## References

* S. Ross, G. J. Gordon and J. A. Bagnell, *A Reduction of Imitation Learning and Structured
  Prediction to No-Regret Online Learning*, AISTATS 2011 (not read; unverified).
* Y. Freund and R. E. Schapire, *A Decision-Theoretic Generalization of On-Line Learning and an
  Application to Boosting*, Journal of Computer and System Sciences 55(1), 119–139, 1997 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Imitation

open Finset
open MathlibExt.Probability.MarkovMixing (tvDist)
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
  (StochasticPolicy stochValue stochQValue occupancy)
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open Cslib.MachineLearning

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-! ### Definitions -/

/-- **Disagreement of a policy with an expert on the states visited by another policy.** Let a
Markov decision process have finitely many states and actions, rewards $r(x, b)$ and transition
probabilities $P(y \mid x, b)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$,
let $s_0$ be a state and $\pi_E$, the expert, a stationary stochastic policy. For a stationary
stochastic policy $\rho$ let $d^\rho(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\rho(x_t = s \mid
x_0 = s_0)$ be its normalized discounted occupancy, and for policies $\rho$ and $\pi$ let
$L_\rho(\pi) = \sum_s d^\rho(s)\, D_{TV}(\pi(\cdot \mid s), \pi_E(\cdot \mid s))$, with $D_{TV}(p,
q) = \frac{1}{2} \sum_a |p(a) - q(a)|$. It is $L_\rho(\pi)$, the disagreement of $\pi$ with the
expert on the states visited by $\rho$.

Source: introduced here as notation. -/
noncomputable def disagreement (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πE : StochasticPolicy S A) (s₀ : S) (ρ π : StochasticPolicy S A) : ℝ :=
  ∑ s, occupancy hM hγ0 hγ1 ρ s₀ s * tvDist (π.prob s) (πE.prob s)

/-- **Mixture of a finite family of policies.** For a finite family of stationary stochastic
policies $\pi_k$ and weights $p_k \ge 0$ with $\sum_k p_k = 1$, the stationary stochastic policy
$\sum_k p_k\, \pi_k(a \mid s)$.

Source: introduced here as notation. -/
noncomputable def mixture {ι : Type*} [Fintype ι] (pol : ι → StochasticPolicy S A)
    (p : Convexity.StdSimplex ℝ ι) : StochasticPolicy S A := fun s =>
  Convexity.StdSimplex.ofWeights (fun a => ∑ k, p.weights k * (pol k).prob s a)
    (fun a => sum_nonneg fun k _ => mul_nonneg (p.weights_nonneg k) ((pol k).prob_nonneg s a))
    (by rw [sum_comm]; simp only [← mul_sum, sum_prob, mul_one]; exact p.total_of_fintype)

/-- **Distribution played by Hedge.** For $N \ge 1$ experts, a learning rate $\eta$ and the loss
vectors $\ell_1, \dots, \ell_m$ of past rounds, the distribution $p(k) = e^{-\eta L_k} / \sum_j
e^{-\eta L_j}$ on the experts, where $L_k = \sum_{t \le m} \ell_t(k)$ is the total loss of the
expert $k$; it is uniform when there is no past round.

Source: the Hedge algorithm of Y. Freund and R. E. Schapire, *A Decision-Theoretic Generalization of
On-Line Learning and an Application to Boosting*, Journal of Computer and System Sciences 55(1),
119–139, 1997 (not read; unverified), from unit weights. -/
noncomputable def hedgePlay {N : ℕ} [NeZero N] (η : ℝ) (ls : List (Fin N → ℝ)) :
    Convexity.StdSimplex ℝ (Fin N) :=
  Convexity.StdSimplex.normalize (Hedge.weights η ls fun _ => 1) fun k => by
    rw [Hedge.weights_apply]
    positivity

/-- **Losses of the rounds of imitation with Hedge.** Let a Markov decision process have finitely
many states and actions, rewards $r(x, b)$ and transition probabilities $P(y \mid x, b)$ that are
nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $s_0$ be a state and $\pi_E$, the
expert, a stationary stochastic policy. For a stationary stochastic policy $\rho$ let $d^\rho(s) =
(1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\rho(x_t = s \mid x_0 = s_0)$ be its normalized discounted
occupancy, and for policies $\rho$ and $\pi$ let $L_\rho(\pi) = \sum_s d^\rho(s)\, D_{TV}(\pi(\cdot
\mid s), \pi_E(\cdot \mid s))$, with $D_{TV}(p, q) = \frac{1}{2} \sum_a |p(a) - q(a)|$. For a finite
class of stationary stochastic policies $\pi_1, \dots, \pi_N$, $N \ge 1$, and a learning rate
$\eta$, the losses of the first $i$ rounds are defined round by round: in round $j$ the learner
plays $\rho_j = \sum_k p_j(k)\, \pi_k$, where $p_j$ is the distribution played by Hedge, $p_j(k)
\propto e^{-\eta \sum_{l < j} \ell_l(k)}$, and the loss of $\pi_k$ in that round is $\ell_j(k) =
L_{\rho_j}(\pi_k)$.

Source: introduced here. -/
noncomputable def daggerRounds (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πE : StochasticPolicy S A) (s₀ : S) {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A)
    (η : ℝ) : ℕ → List (Fin N → ℝ)
  | 0 => []
  | i + 1 => daggerRounds hM hγ0 hγ1 πE s₀ pol η i ++
      [fun k => disagreement hM hγ0 hγ1 πE s₀
        (mixture pol (hedgePlay η (daggerRounds hM hγ0 hγ1 πE s₀ pol η i))) (pol k)]

/-- **Policy played by imitation with Hedge in a round.** Let a Markov decision process have
finitely many states and actions, rewards $r(x, b)$ and transition probabilities $P(y \mid x, b)$
that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$, let $s_0$ be a state and
$\pi_E$, the expert, a stationary stochastic policy. For a stationary stochastic policy $\rho$ let
$d^\rho(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\rho(x_t = s \mid x_0 = s_0)$ be its
normalized discounted occupancy, and for policies $\rho$ and $\pi$ let $L_\rho(\pi) = \sum_s
d^\rho(s)\, D_{TV}(\pi(\cdot \mid s), \pi_E(\cdot \mid s))$, with $D_{TV}(p, q) = \frac{1}{2} \sum_a
|p(a) - q(a)|$. For a finite class of stationary stochastic policies $\pi_1, \dots, \pi_N$, $N \ge
1$, and a learning rate $\eta$, the policy of round $i$ is $\rho_i = \sum_k p_i(k)\, \pi_k$, where
$p_i(k) \propto e^{-\eta \sum_{j < i} L_{\rho_j}(\pi_k)}$ and $\rho_j$ is the policy of round $j$.

Source: introduced here; the training of the learner on the states visited by its own past policies
is the reduction of imitation to online learning of S. Ross, G. J. Gordon and J. A. Bagnell, *A
Reduction of Imitation Learning and Structured Prediction to No-Regret Online Learning*, AISTATS
2011 (not read; unverified). -/
noncomputable def daggerPolicy (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πE : StochasticPolicy S A) (s₀ : S) {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A)
    (η : ℝ) (i : ℕ) : StochasticPolicy S A :=
  mixture pol (hedgePlay η (daggerRounds hM hγ0 hγ1 πE s₀ pol η i))

/-! ### Total variation -/

omit [Fintype S] [DecidableEq S] in
private lemma mixture_prob {ι : Type*} [Fintype ι] (pol : ι → StochasticPolicy S A)
    (p : Convexity.StdSimplex ℝ ι) (s : S) (a : A) :
    (mixture pol p).prob s a = ∑ k, p.weights k * (pol k).prob s a := by
  simp [mixture, prob]

omit [DecidableEq S] in
-- For probability vectors `p` and `q` and a function `f` of spread at most `u`,
-- `∑ a, (q a - p a) f a ≤ u D_TV(p, q)`.
private lemma sum_sub_mul_le [Nonempty A] {p q f : A → ℝ} (hpq : ∑ a, p a = ∑ a, q a) {u : ℝ}
    (hf : ∀ a a', f a - f a' ≤ u) : ∑ a, (q a - p a) * f a ≤ u * tvDist p q := by
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min f
  set c := f a₀ + u / 2 with hcdef
  have hc : ∑ a, (q a - p a) * f a = ∑ a, (q a - p a) * (f a - c) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hpq, sub_self, zero_mul, sub_zero]
  rw [hc, MathlibExt.Probability.MarkovMixing.tvDist, mul_sum, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h1 : |f a - c| ≤ u / 2 := by
    have := hf a a₀
    have := ha₀ a
    rw [abs_le]
    constructor <;> linarith [hcdef]
  calc (q a - p a) * (f a - c) ≤ |q a - p a| * |f a - c| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ |q a - p a| * (u / 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = u * (1 / 2 * |p a - q a|) := by rw [abs_sub_comm]; ring

omit [Fintype S] [DecidableEq S] in
-- The total variation distance of two action laws is in `[0, 1]`.
private lemma tvDist_prob_mem (π π' : StochasticPolicy S A) (s : S) :
    0 ≤ tvDist (π.prob s) (π'.prob s) ∧ tvDist (π.prob s) (π'.prob s) ≤ 1 := by
  unfold MathlibExt.Probability.MarkovMixing.tvDist
  constructor
  · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  · have h : ∑ a, |π.prob s a - π'.prob s a| ≤ ∑ a, (π.prob s a + π'.prob s a) :=
      sum_le_sum fun a _ => (abs_sub _ _).trans (by
        rw [abs_of_nonneg (π.prob_nonneg s a), abs_of_nonneg (π'.prob_nonneg s a)])
    rw [sum_add_distrib, sum_prob, sum_prob] at h
    linarith

omit [Fintype S] [DecidableEq S] in
-- The disagreement with the expert is convex in the policy.
private lemma tvDist_mixture_le {ι : Type*} [Fintype ι] (pol : ι → StochasticPolicy S A)
    (p : Convexity.StdSimplex ℝ ι) (πE : StochasticPolicy S A) (s : S) :
    tvDist ((mixture pol p).prob s) (πE.prob s) ≤
      ∑ k, p.weights k * tvDist ((pol k).prob s) (πE.prob s) := by
  simp only [MathlibExt.Probability.MarkovMixing.tvDist, mixture_prob]
  have hE : ∀ a, πE.prob s a = ∑ k, p.weights k * πE.prob s a := fun a => by
    rw [← sum_mul, p.total_of_fintype, one_mul]
  calc 1 / 2 * ∑ a, |∑ k, p.weights k * (pol k).prob s a - πE.prob s a|
      = 1 / 2 * ∑ a, |∑ k, p.weights k * ((pol k).prob s a - πE.prob s a)| := by
        congr 1
        refine sum_congr rfl fun a _ => ?_
        rw [hE a, ← sum_sub_distrib]
        simp only [mul_sub]
        rw [← hE a]
    _ ≤ 1 / 2 * ∑ a, ∑ k, p.weights k * |(pol k).prob s a - πE.prob s a| := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by norm_num)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
        rw [abs_mul, abs_of_nonneg (p.weights_nonneg k)]
    _ = ∑ k, p.weights k * (1 / 2 * ∑ a, |(pol k).prob s a - πE.prob s a|) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πE : StochasticPolicy S A) (s₀ : S)

private lemma disagreement_mem (ρ π : StochasticPolicy S A) :
    0 ≤ disagreement hM hγ0 hγ1 πE s₀ ρ π ∧ disagreement hM hγ0 hγ1 πE s₀ ρ π ≤ 1 := by
  unfold disagreement
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (Simplex.occupancy_nonneg hM hγ0 hγ1 ρ s₀ s)
      (tvDist_prob_mem π πE s).1
  · calc ∑ s, occupancy hM hγ0 hγ1 ρ s₀ s * tvDist (π.prob s) (πE.prob s)
        ≤ ∑ s, occupancy hM hγ0 hγ1 ρ s₀ s * 1 := sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (tvDist_prob_mem π πE s).2
            (Simplex.occupancy_nonneg hM hγ0 hγ1 ρ s₀ s)
      _ = 1 := by simp only [mul_one]; exact Simplex.sum_occupancy hM hγ0 hγ1 ρ s₀

-- The disagreement of a mixture on the states of `ρ` is at most the average disagreement.
private lemma disagreement_mixture_le {ι : Type*} [Fintype ι] (pol : ι → StochasticPolicy S A)
    (p : Convexity.StdSimplex ℝ ι) (ρ : StochasticPolicy S A) :
    disagreement hM hγ0 hγ1 πE s₀ ρ (mixture pol p) ≤
      ∑ k, p.weights k * disagreement hM hγ0 hγ1 πE s₀ ρ (pol k) := by
  unfold disagreement
  calc ∑ s, occupancy hM hγ0 hγ1 ρ s₀ s * tvDist ((mixture pol p).prob s) (πE.prob s)
      ≤ ∑ s, occupancy hM hγ0 hγ1 ρ s₀ s *
          ∑ k, p.weights k * tvDist ((pol k).prob s) (πE.prob s) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (tvDist_mixture_le pol p πE s)
          (Simplex.occupancy_nonneg hM hγ0 hγ1 ρ s₀ s)
    _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun s _ => by ring

/-! ### The cost of imitation -/

-- The performance difference lemma, bounded with the disagreement on the policy's own states.
private lemma value_sub_le (π : StochasticPolicy S A) {u : ℝ}
    (hu : ∀ s a a', stochQValue hM hγ0 hγ1 πE s a - stochQValue hM hγ0 hγ1 πE s a' ≤ u) :
    stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 π s₀ ≤
      u / (1 - γ) * disagreement hM hγ0 hγ1 πE s₀ π π := by
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := πE.sum_prob s₀
    simp at this
  have hpd := Simplex.performance_difference hM hγ0 hγ1 πE π s₀
  have hpt : ∀ s, -∑ a, π.prob s a * Simplex.advantage hM hγ0 hγ1 πE s a ≤
      u * tvDist (π.prob s) (πE.prob s) := fun s => by
    have h0 := Simplex.sum_prob_mul_advantage hM hγ0 hγ1 πE s
    have : -∑ a, π.prob s a * Simplex.advantage hM hγ0 hγ1 πE s a =
        ∑ a, (πE.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 πE s a := by
      have e : ∀ ρ : StochasticPolicy S A, ∑ a, ρ.prob s a * Simplex.advantage hM hγ0 hγ1 πE s a =
          ∑ a, ρ.prob s a * stochQValue hM hγ0 hγ1 πE s a - stochValue M γ hM hγ0 hγ1 πE s :=
        fun ρ => by
          simp only [Simplex.advantage, mul_sub, sum_sub_distrib, ← sum_mul, ρ.sum_prob, one_mul]
      rw [e π]
      rw [e πE] at h0
      simp only [sub_mul, sum_sub_distrib]
      linarith
    rw [this]
    exact sum_sub_mul_le (by rw [π.sum_prob, πE.sum_prob]) (hu s)
  have hγ : 0 < 1 - γ := by linarith
  rw [disagreement, mul_sum]
  have : stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
      (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 π s₀ s *
        (-∑ a, π.prob s a * Simplex.advantage hM hγ0 hγ1 πE s a) := by
    rw [show stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 π s₀ =
      -(stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M γ hM hγ0 hγ1 πE s₀) by ring, hpd]
    simp only [mul_neg, sum_neg_distrib]
  rw [this, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hd := Simplex.occupancy_nonneg hM hγ0 hγ1 π s₀ s
  calc (1 - γ)⁻¹ * (occupancy hM hγ0 hγ1 π s₀ s *
        -∑ a, π.prob s a * Simplex.advantage hM hγ0 hγ1 πE s a)
      ≤ (1 - γ)⁻¹ * (occupancy hM hγ0 hγ1 π s₀ s * (u * tvDist (π.prob s) (πE.prob s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt s) hd) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-! ### Imitation with Hedge -/

section Hedge

variable {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A) (η : ℝ)

private lemma daggerRounds_succ (i : ℕ) :
    daggerRounds hM hγ0 hγ1 πE s₀ pol η (i + 1) = daggerRounds hM hγ0 hγ1 πE s₀ pol η i ++
      [fun k => disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) (pol k)] :=
  rfl

private lemma length_daggerRounds (n : ℕ) : (daggerRounds hM hγ0 hγ1 πE s₀ pol η n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [daggerRounds_succ, List.length_append, ih, List.length_singleton]

private lemma bounded_daggerRounds (n : ℕ) :
    Hedge.Bounded (daggerRounds hM hγ0 hγ1 πE s₀ pol η n) := by
  induction n with
  | zero => intro ℓ h; simp [daggerRounds] at h
  | succ n ih =>
    intro ℓ h k
    rw [daggerRounds_succ, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih ℓ h k
    · exact disagreement_mem hM hγ0 hγ1 πE s₀ _ _

private lemma expertLoss_daggerRounds (n : ℕ) (k : Fin N) :
    Hedge.expertLoss k (daggerRounds hM hγ0 hγ1 πE s₀ pol η n) =
      ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i)
        (pol k) := by
  induction n with
  | zero => simp [daggerRounds, Hedge.expertLoss]
  | succ n ih =>
    rw [sum_range_succ, ← ih, daggerRounds_succ]
    simp [Hedge.expertLoss, List.map_append, List.sum_append]

omit [Fintype S] [DecidableEq S] [Fintype A] in
-- The loss of a Hedge round is the mean loss under the distribution that Hedge plays.
private lemma roundLoss_eq (ls : List (Fin N → ℝ)) (ℓ : Fin N → ℝ) :
    Hedge.roundLoss (Hedge.weights η ls fun _ => 1) ℓ = ∑ k, (hedgePlay η ls).weights k * ℓ k := by
  have hpos : ∀ k, 0 < Hedge.weights η ls (fun _ => 1) k := fun k => by
    rw [Hedge.weights_apply]
    positivity
  have htot : 0 < ∑ j, Hedge.weights η ls (fun _ => 1) j :=
    sum_pos (fun j _ => hpos j) univ_nonempty
  simp only [hedgePlay, Convexity.StdSimplex.normalize_weights,
    Convexity.StdSimplex.normalizeWeights_of_pos htot, Hedge.roundLoss, Hedge.total, sum_div]
  exact sum_congr rfl fun k _ => by ring

private lemma algLoss_daggerRounds (n : ℕ) :
    Hedge.algLoss η (daggerRounds hM hγ0 hγ1 πE s₀ pol η n) (fun _ => 1) =
      ∑ i ∈ range n, ∑ k, (hedgePlay η (daggerRounds hM hγ0 hγ1 πE s₀ pol η i)).weights k *
        disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) (pol k) := by
  induction n with
  | zero => simp [daggerRounds, Hedge.algLoss]
  | succ n ih =>
    rw [daggerRounds_succ, Hedge.algLoss_append, ih, sum_range_succ]
    congr 1
    simp only [Hedge.algLoss, add_zero]
    rw [roundLoss_eq]

-- The regret of imitation with Hedge against every policy of the class.
private lemma dagger_regret_le (hη : 0 < η) (n : ℕ) (k : Fin N) :
    ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i)
        (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) -
      ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i)
        (pol k) ≤ Real.log N / η + η * n / 8 := by
  have h1 : ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i)
        (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) ≤
      Hedge.algLoss η (daggerRounds hM hγ0 hγ1 πE s₀ pol η n) (fun _ => 1) := by
    rw [algLoss_daggerRounds]
    exact sum_le_sum fun i _ => disagreement_mixture_le hM hγ0 hγ1 πE s₀ pol _ _
  have h2 := Hedge.algLoss_le_hoeffding hη (daggerRounds hM hγ0 hγ1 πE s₀ pol η n)
    (bounded_daggerRounds hM hγ0 hγ1 πE s₀ pol η n) k
  rw [expertLoss_daggerRounds, length_daggerRounds] at h2
  linarith

end Hedge

/-! ### The theorems -/

/-- **With $u$ a bound on the spread of the action values of the expert and $0 \le \gamma < 1$, the
loss of a policy that imitates the expert is at most $u/(1 - \gamma)$ times its disagreement with
the expert on its own states, and a learner of regret $R$ on these disagreements over $n \ge 1$
rounds has a policy within $u(\varepsilon + R/n)/(1 - \gamma)$ of the expert, where $\varepsilon$ is
the average disagreement on the learner's states of the best policy of the class.** Let a Markov
decision process have finitely many states and actions, rewards $r(x, b)$ and transition
probabilities $P(y \mid x, b)$ that are nonnegative and sum to $1$ over $y$. Let $0 \le \gamma < 1$,
let $s_0$ be a state and let $\pi_E$, the expert, be a stationary stochastic policy (possibly
deterministic). For a stationary stochastic policy $\rho$, let $V^\rho$ be its value and
$d^\rho(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\rho(x_t = s \mid x_0 = s_0)$ its normalized
discounted occupancy; let $Q^{\pi_E}$ be the action value of the expert. For policies $\rho$ and
$\pi$, let $L_\rho(\pi) = \sum_s d^\rho(s) \, D_{TV}(\pi(\cdot \mid s), \pi_E(\cdot \mid s))$, with
$D_{TV}(p, q) = \frac{1}{2} \sum_a |p(a) - q(a)|$: the disagreement of $\pi$ with the expert on the
states visited by $\rho$. For a deterministic expert, $D_{TV}$ is the probability that $\pi$ takes
another action than the expert. Assume that $Q^{\pi_E}(s, a) - Q^{\pi_E}(s, a') \le u$ for all $s$,
$a$ and $a'$. Then:

1. for every policy $\pi$, $V^{\pi_E}(s_0) - V^\pi(s_0) \le \frac{u}{1 - \gamma} L_\pi(\pi)$;
2. let $\pi_k$, for $k$ in a set of $N$ indices, be a class of policies, let
   $\rho_0, \rho_1, \dots$ be the policies of a learner, let $n \ge 1$, and let $R$ be such that
   $\sum_{i < n} L_{\rho_i}(\rho_i) - \sum_{i < n} L_{\rho_i}(\pi_k) \le R$ for every $k$ (the
   regret of the learner against the losses $L_{\rho_i}$). Then some $i < n$ satisfies, for every
   $k$, $V^{\pi_E}(s_0) - V^{\rho_i}(s_0) \le
   \frac{u}{1 - \gamma} \bigl(\frac{1}{n} \sum_{j < n} L_{\rho_j}(\pi_k) + \frac{R}{n}\bigr)$;
3. let $N \ge 1$ and $\eta > 0$, and let the learner play in round $i$ the mixture
   $\rho_i(a \mid s) = \sum_k p_i(k) \pi_k(a \mid s)$, where
   $p_i(k)$ is proportional to $\exp(-\eta \sum_{j < i} L_{\rho_j}(\pi_k))$ (Hedge). Then for every
   $n \ge 1$ some $i < n$ satisfies, for every $k$, $V^{\pi_E}(s_0) - V^{\rho_i}(s_0) \le
   \frac{u}{1 - \gamma} \bigl(\frac{1}{n} \sum_{j < n} L_{\rho_j}(\pi_k) +
   \frac{\log N}{\eta n} + \frac{\eta}{8}\bigr)$;
4. for $N \ge 1$ and the learning rate $\eta = \sqrt{8 \log N / n}$, the policies $\rho_i$ of item 3
   satisfy the same bound with $\sqrt{\log N / (2n)}$ in place of the last two terms.

Source: in a finite-horizon setting, bounds of the same kind for item 1 and for the policies of a
learner of small regret on the states of its own past policies are known: S. Ross, G. J. Gordon and
J. A. Bagnell, *A Reduction of Imitation Learning and Structured Prediction to No-Regret Online
Learning*, AISTATS 2011 (not read; unverified). Derived here: the discounted statements of items 1
to 4, with their proofs. -/
theorem value_sub_le_of_regret {u : ℝ}
    (hu : ∀ s a a', stochQValue hM hγ0 hγ1 πE s a - stochQValue hM hγ0 hγ1 πE s a' ≤ u) :
    (∀ π : StochasticPolicy S A, stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 π s₀ ≤
      u / (1 - γ) * disagreement hM hγ0 hγ1 πE s₀ π π) ∧
    (∀ {N : ℕ} (pol : Fin N → StochasticPolicy S A) (ρ : ℕ → StochasticPolicy S A) (n : ℕ)
      (R : ℝ), 0 < n →
      (∀ k, ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ i) (ρ i) -
        ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ i) (pol k) ≤ R) →
      ∃ i < n, ∀ k, stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 (ρ i) s₀ ≤
        u / (1 - γ) * ((∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ j) (pol k)) / n +
          R / n)) ∧
    (∀ {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A) (η : ℝ) (n : ℕ), 0 < η → 0 < n →
      ∃ i < n, ∀ k, stochValue M γ hM hγ0 hγ1 πE s₀ -
          stochValue M γ hM hγ0 hγ1 (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) s₀ ≤
        u / (1 - γ) * ((∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀
          (daggerPolicy hM hγ0 hγ1 πE s₀ pol η j) (pol k)) / n + Real.log N / (η * n) + η / 8)) ∧
    (∀ {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A) (n : ℕ), 0 < n →
      ∃ i < n, ∀ k, stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1
          (daggerPolicy hM hγ0 hγ1 πE s₀ pol √(8 * Real.log N / n) i) s₀ ≤
        u / (1 - γ) * ((∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀
          (daggerPolicy hM hγ0 hγ1 πE s₀ pol √(8 * Real.log N / n) j) (pol k)) / n +
            √(Real.log N / (2 * n)))) := by
  have hγ : 0 < 1 - γ := by linarith
  have hu0 : 0 ≤ u := by
    have hA : (univ : Finset A).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := πE.sum_prob s₀
      rw [h, sum_empty] at this
      exact zero_ne_one this
    obtain ⟨a, -⟩ := hA
    simpa using hu s₀ a a
  have hc : 0 ≤ u / (1 - γ) := div_nonneg hu0 hγ.le
  have item1 := fun π => value_sub_le hM hγ0 hγ1 πE s₀ π hu
  have item2 : ∀ {N : ℕ} (pol : Fin N → StochasticPolicy S A) (ρ : ℕ → StochasticPolicy S A)
      (n : ℕ) (R : ℝ), 0 < n →
      (∀ k, ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ i) (ρ i) -
        ∑ i ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ i) (pol k) ≤ R) →
      ∃ i < n, ∀ k, stochValue M γ hM hγ0 hγ1 πE s₀ - stochValue M γ hM hγ0 hγ1 (ρ i) s₀ ≤
        u / (1 - γ) * ((∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ j) (pol k)) / n +
          R / n) := by
    intro N pol ρ n R hn hR
    obtain ⟨i, hi, hmin⟩ := exists_min_image (range n)
      (fun i => disagreement hM hγ0 hγ1 πE s₀ (ρ i) (ρ i)) (nonempty_range_iff.2 hn.ne')
    refine ⟨i, mem_range.1 hi, fun k => (item1 (ρ i)).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsum : (n : ℝ) * disagreement hM hγ0 hγ1 πE s₀ (ρ i) (ρ i) ≤
        ∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀ (ρ j) (ρ j) := by
      have := sum_le_sum fun j hj => hmin j hj
      simpa [sum_const, card_range, nsmul_eq_mul] using this
    rw [← add_div, le_div_iff₀ hnR, mul_comm]
    linarith [hR k]
  have item3 : ∀ {N : ℕ} [NeZero N] (pol : Fin N → StochasticPolicy S A) (η : ℝ) (n : ℕ),
      0 < η → 0 < n →
      ∃ i < n, ∀ k, stochValue M γ hM hγ0 hγ1 πE s₀ -
          stochValue M γ hM hγ0 hγ1 (daggerPolicy hM hγ0 hγ1 πE s₀ pol η i) s₀ ≤
        u / (1 - γ) * ((∑ j ∈ range n, disagreement hM hγ0 hγ1 πE s₀
          (daggerPolicy hM hγ0 hγ1 πE s₀ pol η j) (pol k)) / n + Real.log N / (η * n) +
            η / 8) := by
    intro N _ pol η n hη hn
    obtain ⟨i, hi, h⟩ := item2 pol (daggerPolicy hM hγ0 hγ1 πE s₀ pol η) n
      (Real.log N / η + η * n / 8) hn fun k => dagger_regret_le hM hγ0 hγ1 πE s₀ pol η hη n k
    refine ⟨i, hi, fun k => (h k).trans (le_of_eq ?_)⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    congr 1
    field_simp
    ring
  refine ⟨item1, item2, item3, ?_⟩
  intro N _ pol n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)).eq_or_lt with hN | hN
  · -- with a single policy the learner always plays it, and its regret is `0`
    have hsub : Subsingleton (Fin N) := hN ▸ inferInstanceAs (Subsingleton (Fin 1))
    obtain ⟨i, hi, h⟩ := item2 pol
      (daggerPolicy hM hγ0 hγ1 πE s₀ pol √(8 * Real.log N / n)) n 0 hn fun k => by
        rw [← sum_sub_distrib]
        refine sum_nonpos fun i _ => sub_nonpos.2 ?_
        refine (disagreement_mixture_le hM hγ0 hγ1 πE s₀ pol _ _).trans (le_of_eq ?_)
        have hp := (hedgePlay √(8 * Real.log N / n)
          (daggerRounds hM hγ0 hγ1 πE s₀ pol √(8 * Real.log N / n) i)).total_of_fintype
        rw [Fintype.sum_subsingleton _ k] at hp ⊢
        rw [hp, one_mul]
    refine ⟨i, hi, fun k => (h k).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    have := Real.sqrt_nonneg (Real.log N / (2 * n))
    rw [zero_div]
    linarith
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hη : 0 < √(8 * Real.log N / n) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨i, hi, h⟩ := item3 pol √(8 * Real.log N / n) n hη hn
  refine ⟨i, hi, fun k => (h k).trans (le_of_eq ?_)⟩
  have htuned := Hedge.hoeffdingBound_tuned hnR hL
  unfold Hedge.hoeffdingBound at htuned
  have hsq : √(n * Real.log N / 2) = n * √(Real.log N / (2 * n)) := by
    rw [show (n : ℝ) * Real.log N / 2 = n ^ 2 * (Real.log N / (2 * n)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]
  have key : Real.log N / (√(8 * Real.log N / n) * n) + √(8 * Real.log N / n) / 8 =
      √(Real.log N / (2 * n)) := by
    have e : Real.log N / (√(8 * Real.log N / n) * n) + √(8 * Real.log N / n) / 8 =
        (Real.log N / √(8 * Real.log N / n) + √(8 * Real.log N / n) * n / 8) / n := by
      field_simp
    rw [e, htuned, hsq]
    field_simp
  rw [add_assoc, key]

/-- **For $0 < \gamma < 1$ and $0 \le \varepsilon \le 1$, a disagreement $\varepsilon$ on the states
of the expert can cost $\gamma\varepsilon/((1 - \gamma)(1 - \gamma + \gamma\varepsilon))$.** Let $0
< \gamma < 1$ and $0 \le \varepsilon \le 1$. There are a Markov decision process with the two states
$\top$ and $\bot$, two actions, rewards in $[0, 1]$ and transition probabilities that are
nonnegative and sum to $1$, and two stationary stochastic policies, an expert $\pi_E$ and a policy
$\pi$, with the following properties. Let $V^{\pi_E}$ and $V^\pi$ be their values with the discount
$\gamma$, let $d(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_{\pi_E}(x_t = s \mid x_0 = \top)$ be
the normalized discounted occupancy of the expert from $\top$, and let $D_{TV}(p, q) = \frac{1}{2}
\sum_a |p(a) - q(a)|$.

1. $\sum_s d(s) \, D_{TV}(\pi(\cdot \mid s), \pi_E(\cdot \mid s)) = \varepsilon$: on the states
   visited by the expert, the disagreement of $\pi$ with the expert is $\varepsilon$.
2. $V^{\pi_E}(\top) - V^\pi(\top) =
   \frac{\gamma\varepsilon}{(1 - \gamma)(1 - \gamma + \gamma\varepsilon)}$.
3. If $\gamma\varepsilon \le 1 - \gamma$, then
   $V^{\pi_E}(\top) - V^\pi(\top) \ge \frac{\gamma\varepsilon}{2(1 - \gamma)^2}$.
4. The action values $Q^{\pi_E}(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) V^{\pi_E}(y)$ of
   the expert satisfy $Q^{\pi_E}(s, a) - Q^{\pi_E}(s, a') \le \gamma$ for all $s$, $a$ and $a'$.

So a disagreement $\varepsilon$ on the expert's states can cost of order
$\varepsilon / (1 - \gamma)^2$, although the action values of the expert at a state differ by at
most $\gamma$.

Source: in a finite-horizon setting, a cost of order $T^2 \varepsilon$ over a horizon $T$ for a
disagreement $\varepsilon$ on the states of the expert is known: S. Ross, G. J. Gordon and J. A.
Bagnell, *A Reduction of Imitation Learning and Structured Prediction to No-Regret Online Learning*,
AISTATS 2011 (not read; unverified). Derived here: the discounted example and its exact loss, with
their proofs. -/
theorem exists_compounding_error {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    ∃ (M : MDP Bool Bool ℝ) (hM : M.Stochastic) (πE π : StochasticPolicy Bool Bool),
      (∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) ∧
      disagreement hM hγ0.le hγ1 πE true πE π = ε ∧
      stochValue M γ hM hγ0.le hγ1 πE true - stochValue M γ hM hγ0.le hγ1 π true =
        γ * ε / ((1 - γ) * (1 - γ + γ * ε)) ∧
      (γ * ε ≤ 1 - γ → γ * ε / (2 * (1 - γ) ^ 2) ≤
        stochValue M γ hM hγ0.le hγ1 πE true - stochValue M γ hM hγ0.le hγ1 π true) ∧
      ∀ s a a', stochQValue hM hγ0.le hγ1 πE s a - stochQValue hM hγ0.le hγ1 πE s a' ≤ γ := by
  let M : MDP Bool Bool ℝ :=
    { reward := fun s _ => if s then 1 else 0
      prob := fun _ a s' => if a = s' then 1 else 0 }
  have hM : M.Stochastic := by
    refine ⟨fun s a s' => by simp only [M]; split_ifs <;> norm_num, fun s a => ?_⟩
    cases a <;> simp [M]
  let πE : StochasticPolicy Bool Bool := ofDet fun _ => true
  let π : StochasticPolicy Bool Bool := fun s =>
    if s then mix ε hε0 hε1 πE (ofDet fun _ => false) s else ofDet (fun _ => false) s
  have hπE : ∀ s a, πE.prob s a = if a = true then 1 else 0 := fun s a => ofDet_prob _ s a
  have hπt : ∀ a, π.prob true a = (1 - ε) * (if a = true then 1 else 0) +
      ε * (if a = false then 1 else 0) := fun a => by
    change (mix ε hε0 hε1 πE (ofDet fun _ => false)).prob true a = _
    rw [mix_prob, hπE, ofDet_prob]
  have hπf : ∀ a, π.prob false a = if a = false then 1 else 0 := fun a => by
    change (ofDet fun _ => false).prob false a = _
    rw [ofDet_prob]
  have hγ : 0 < 1 - γ := by linarith
  have hd : 0 < 1 - γ + γ * ε := by nlinarith
  -- the values of the expert
  have hEf := Simplex.stochValue_eq hM hγ0.le hγ1 πE false
  have hEt := Simplex.stochValue_eq hM hγ0.le hγ1 πE true
  simp only [Fintype.sum_bool, hπE, qValue, M] at hEf hEt
  norm_num at hEf hEt
  have hVEt : stochValue M γ hM hγ0.le hγ1 πE true = 1 / (1 - γ) := by
    field_simp
    linear_combination hEt
  have hVEf : stochValue M γ hM hγ0.le hγ1 πE false = γ / (1 - γ) := by
    rw [hEf, hVEt]
    ring
  -- the values of the imitating policy
  have hPf := Simplex.stochValue_eq hM hγ0.le hγ1 π false
  have hPt := Simplex.stochValue_eq hM hγ0.le hγ1 π true
  simp only [Fintype.sum_bool, hπt, hπf, qValue, M] at hPf hPt
  norm_num at hPf hPt
  have hVf : stochValue M γ hM hγ0.le hγ1 π false = 0 := by
    have h : (1 - γ) * stochValue M γ hM hγ0.le hγ1 π false = 0 := by linear_combination hPf
    exact (mul_eq_zero.1 h).resolve_left hγ.ne'
  have hVt : stochValue M γ hM hγ0.le hγ1 π true = 1 / (1 - γ + γ * ε) := by
    field_simp
    linear_combination hPt + γ * ε * hVf
  have hgap : stochValue M γ hM hγ0.le hγ1 πE true - stochValue M γ hM hγ0.le hγ1 π true =
      γ * ε / ((1 - γ) * (1 - γ + γ * ε)) := by
    rw [hVEt, hVt]
    field_simp
    ring
  -- the disagreement on the states of the expert, which never leaves `true`
  have hTVt : tvDist (π.prob true) (πE.prob true) = ε := by
    simp only [MathlibExt.Probability.MarkovMixing.tvDist, Fintype.sum_bool, hπt, hπE]
    norm_num
    rw [abs_of_nonneg hε0]
    ring
  have hdis : disagreement hM hγ0.le hγ1 πE true πE π = ε := by
    simp only [disagreement, Simplex.occupancy]
    rw [Simplex.sum_visitation_mul]
    have hW := Simplex.mrpValue_eq (Simplex.policyKernel_mem hM πE) hγ0.le hγ1
      (fun s => tvDist (π.prob s) (πE.prob s)) true
    simp only [Fintype.sum_bool, Simplex.policyKernel, hπE, M, hTVt] at hW
    norm_num at hW
    linear_combination hW
  -- the spread of the action values of the expert
  have hQ : ∀ s a, stochQValue hM hγ0.le hγ1 πE s a =
      (if s then 1 else 0) + γ * stochValue M γ hM hγ0.le hγ1 πE a := fun s a => by
    simp only [Simplex.stochQValue, qValue, Fintype.sum_bool, M]
    cases a <;> simp
  refine ⟨M, hM, πE, π, fun s a => by cases s <;> simp [M], hdis, hgap, fun h => ?_,
    fun s a a' => ?_⟩
  · rw [hgap]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  · rw [hQ, hQ]
    have h1 : stochValue M γ hM hγ0.le hγ1 πE true - stochValue M γ hM hγ0.le hγ1 πE false = 1 := by
      rw [hVEt, hVEf]
      field_simp
    cases a <;> cases a' <;> nlinarith

end Cslib.Algorithms.Lean.MarkovDecision.Imitation
