/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
import CSLibExt.MachineLearning.HedgeTuning
import Mathlib.Algebra.BigOperators.Field

/-!
# Imitating an expert whose reward is unknown, as a game

An expert acts in a finite discounted decision process. Its reward is unknown: it is only known
to be $\sum_i w_i \varphi_i$ for a law $w$ on known features $\varphi_1, \dots, \varphi_k$ with
values in $[0, 1]$. Can one find a policy that is as good as the expert, whatever the law $w$?

* `rewardValue`: the value of a stationary policy for a reward, from start weights.
* `hedgeWeights`: the weights of multiplicative weights (Hedge) on the features.
* `IsApprenticeRun`: $T$ rounds in which Hedge, with rate $\sqrt{8 \log k / T}$, weights the
  features by how far the earlier policies fall short of target values $\mu^E_i$, and the policy
  of each round is optimal up to $\varepsilon$, among all stationary policies, for the weighted
  reward.
* `mixture_is_stationary`: for $0 \le \gamma < 1$ and nonnegative start weights, a mixture of
  finitely many stationary policies with nonnegative weights of sum $1$ has the discounted
  occupancy, and the values, of one stationary policy.
* `apprentice_margin`: for $0 \le \gamma < 1$, a start law, features in $[0, 1]$, targets in
  $[0, H]$ with $H = 1/(1 - \gamma)$, and $T \ge 1$ rounds, if a stationary policy exceeds every
  target by at least $c$, the mean of the rounds exceeds every target by at least
  $c - \varepsilon - 2H \sqrt{\log k/(2T)}$; one stationary policy has the means as values.
* `apprentice_with_estimates`: under the same conditions, with targets that differ from the values
  of a stationary expert by amounts in $[l, h]$, for every law $w$ on the features the mean value of
  the rounds for $\sum_i w_i \varphi_i$ is at least that of the expert minus $(\varepsilon + 2H
  \sqrt{\log k/(2T)} + h - l)$.
* `apprentice_as_good_as_expert`: the same with the values of the expert as targets, without
  the term $h - l$.

**Reading.** The run uses only the values $\mu^E_i$ of the expert, not its policy and not the
law $w$; the guarantee holds for every law $w$ chosen afterwards, and for one stationary policy
whose values are the means of the run. When some stationary policy is above the values of the
expert in every feature by $c$, the mean of the run is above them by $c$ in every feature, up to
$\varepsilon + 2H \sqrt{\log k/(2T)}$. With estimated values of the expert the bound loses the
spread $h - l$ of the errors: $2\delta$ for errors in $[-\delta, \delta]$, $\delta$ for errors in
$[0, \delta]$.

Nothing is claimed about estimating the values of the expert from demonstrations, rewards
outside the span of the features, or how the policy of each round is computed.

## References

* U. Syed and R. E. Schapire, *A game-theoretic approach to apprenticeship learning*, Advances in
  Neural Information Processing Systems 20 (NIPS 2007).
* P. Abbeel and A. Y. Ng, *Apprenticeship learning via inverse reinforcement learning*, Proceedings
  of the 21st International Conference on Machine Learning (ICML 2004).
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994.
* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences 55 (1997).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ImitationAsAGame

open Finset
open Real (exp log)

variable {S A : Type*} [Fintype S] [Fintype A] {k : ℕ}

/-- **Value of a stationary policy for a reward, from start weights.** Let $M$ be a Markov decision
process with a finite set of states $S$, a finite set of actions $A$ and transition probabilities
$P(s, a, s')$, nonnegative and summing to $1$ over $s'$, let $0 \le \gamma < 1$, let
$\nu : S \to \mathbb{R}$ be start weights, let $g : S \times A \to \mathbb{R}$ be a reward and let
$\pi$ be a stationary stochastic policy, with $\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$.
The value of $\pi$ for $g$ from $\nu$ is $\sum_s \nu(s) V(s)$, where $V$ is the unique solution of

$$V(s) = \sum_a \pi(a \mid s) \Bigl(g(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\Bigr).$$

The reward of $M$ is replaced by $g$; it is not used.

Source: for a feature $g$, this is the feature expectation of P. Abbeel and A. Y. Ng,
*Apprenticeship learning via inverse reinforcement learning*, Proceedings of the 21st International
Conference on Machine Learning (ICML 2004). -/
noncomputable def rewardValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ν : S → ℝ) (g : S → A → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) : ℝ :=
  letI := Classical.decEq S
  Simplex.policyObjective (M := { M with reward := g }) hM hγ0 hγ1 ν
    fun s => Convexity.StdSimplex.ofWeights (π s) (hπ.1 s) (hπ.2 s)

/-- **The value of a stationary policy as a weighted sum of state values.** In the setting of
`rewardValue`, the value of $\pi$ for $g$ from $\nu$ is $\sum_s \nu(s) V(s)$, with $V$ the value
function of $\pi$ for the reward $g$.

Source: derived here. -/
theorem rewardValue_eq_sum (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ν : S → ℝ) (g : S → A → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    rewardValue M γ hM hγ0 hγ1 ν g π hπ =
      ∑ s, ν s * stochPolicyValue { M with reward := g } γ hM hγ0 hγ1 π hπ s := by
  letI := Classical.decEq S
  have h : Simplex.stochValue { M with reward := g } γ hM hγ0 hγ1
      (fun s => Convexity.StdSimplex.ofWeights (π s) (hπ.1 s) (hπ.2 s)) =
      stochPolicyValue { M with reward := g } γ hM hγ0 hγ1 π hπ :=
    eq_stochPolicyValue (M := { M with reward := g }) hM hγ0 hγ1 hπ fun s =>
      (Simplex.stochValue_eq (M := { M with reward := g }) hM hγ0 hγ1 _ s).trans (by
        simp only [Simplex.StochasticPolicy.prob, Convexity.StdSimplex.ofWeights_weights])
  exact sum_congr rfl fun s _ => congrArg (ν s * ·) (congrFun h s)

/-- **Hedge weights on $k$ features.** Let $\eta$ and $H$ be real numbers and let $c_s(i)$ be real
costs of the features $i = 1, \dots, k$ in the rounds $s = 0, 1, 2, \dots$. In round $t$ the weight
of feature $i$ is

$$x_t(i) = \frac{e^{-\eta L_t(i)}}{\sum_j e^{-\eta L_t(j)}}, \qquad
L_t(i) = \sum_{s < t} \frac{c_s(i) + H}{2H},$$

the weights of multiplicative weights from equal weights on the losses $(c_s(i) + H)/(2H)$, read as
$0$ when $H = 0$. For $k \ge 1$ they are positive and sum to $1$; for $k = 0$ there are no weights.

Source: the algorithm Hedge of Y. Freund and R. E. Schapire, *A decision-theoretic generalization of
on-line learning and an application to boosting*, Journal of Computer and System Sciences 55 (1997).
-/
noncomputable def hedgeWeights (η H : ℝ) (c : ℕ → Fin k → ℝ) (t : ℕ) (i : Fin k) : ℝ :=
  Real.softmax (fun j => -η * ∑ s ∈ range t, (c s j + H) / (2 * H)) i

/-- **A run of the apprentice.** Let $M$ be a Markov decision process with a finite set of states
$S$, a finite set of actions $A$ and transition probabilities $P(s, a, s')$, nonnegative and summing
to $1$ over $s'$; its rewards are not used. Let $0 \le \gamma < 1$, $H = 1/(1 - \gamma)$, and let
$\nu : S \to \mathbb{R}$ be start weights. For a reward $g : S \times A \to \mathbb{R}$ and a
stationary stochastic policy $\pi$, with $\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$, let
$V_g(\pi) = \sum_s \nu(s) V(s)$, where $V$ is the unique solution of
$V(s) = \sum_a \pi(a \mid s) (g(s, a) + \gamma \sum_{s'} P(s, a, s') V(s'))$. Let
$\varphi_1, \dots, \varphi_k : S \times A \to \mathbb{R}$ be features and
$\mu_i(\pi) = V_{\varphi_i}(\pi)$. Let $\mu^E \in \mathbb{R}^k$ be target values, $T$ a number of
rounds and $\varepsilon$ a real number. Stationary stochastic policies $\pi_0, \pi_1, \dots$ form a
run of $T$ rounds with error $\varepsilon$ when, for every $t < T$ and every stationary stochastic
policy $\pi$, $V_{g_t}(\pi_t) \ge V_{g_t}(\pi) - \varepsilon$, where $g_t = \sum_i x_t(i) \varphi_i$
and

$$x_t(i) = \frac{e^{-\eta L_t(i)}}{\sum_j e^{-\eta L_t(j)}}, \qquad
L_t(i) = \sum_{s < t} \frac{\mu_i(\pi_s) - \mu^E_i + H}{2H}, \qquad \eta = \sqrt{8 \log k / T},$$

with $\log 0 = 0$ and $x/0 = 0$. So the policy of each round is optimal up to $\varepsilon$ among
all stationary stochastic policies for the reward weighted by Hedge, which puts more weight on the
features in which the earlier policies fall short of their targets. Every real $\varepsilon$ is
allowed.

Source: the algorithm of U. Syed and R. E. Schapire, *A game-theoretic approach to apprenticeship
learning*, Advances in Neural Information Processing Systems 20 (NIPS 2007), multiplicative weights
over the features played against a planner. -/
def IsApprenticeRun (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ν : S → ℝ) (φ : Fin k → S → A → ℝ) (μE : Fin k → ℝ) (T : ℕ) (ε : ℝ)
    (π : ℕ → S → A → ℝ) (hπ : ∀ t, IsRowStochastic (π t)) : Prop :=
  ∀ t < T, ∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
    let x := hedgeWeights (√(8 * log k / T)) (1 - γ)⁻¹
      (fun s j => rewardValue M γ hM hγ0 hγ1 ν (φ j) (π s) (hπ s) - μE j) t
    rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, x i * φ i s a) π' hπ' ≤
      rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, x i * φ i s a) (π t) (hπ t) + ε

open Cslib.MachineLearning.Hedge

-- The value from start weights is the occupancy-weighted sum of the reward.
private theorem rewardValue_eq [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν : S → ℝ) (g : S → A → ℝ) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) :
    rewardValue M γ hM hγ0 hγ1 ν g π hπ =
      (1 - γ)⁻¹ * ∑ p : S × A, occupancy M γ hM hγ0 hγ1 π hπ ν p * g p.1 p.2 :=
  (rewardValue_eq_sum M γ hM hγ0 hγ1 ν g π hπ).trans
    (sum_mul_stochPolicyValue (M := { M with reward := g }) hM hγ0 hγ1 hπ ν)

-- The value of a weighted sum of rewards is the weighted sum of the values.
private theorem rewardValue_sum {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν : S → ℝ) {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (φ : ι → S → A → ℝ) {π : S → A → ℝ} (hπ : IsRowStochastic π) :
    rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) π hπ =
      ∑ i, w i * rewardValue M γ hM hγ0 hγ1 ν (φ i) π hπ := by
  classical
  simp only [rewardValue_eq hM hγ0 hγ1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

-- From a start law, the value of a reward in `[0, 1]` lies in `[0, 1 / (1 - γ)]`.
private theorem rewardValue_mem {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s) (hν1 : ∑ s, ν s = 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) {g : S → A → ℝ}
    (hg : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1) :
    0 ≤ rewardValue M γ hM hγ0 hγ1 ν g π hπ ∧ rewardValue M γ hM hγ0 hγ1 ν g π hπ ≤ (1 - γ)⁻¹ := by
  classical
  rw [rewardValue_eq hM hγ0 hγ1]
  have hocc := occupancy_nonneg hM hγ0 hγ1 hπ hν0
  have hsum := sum_occupancy hM hγ0 hγ1 hπ hν1
  have hpos : 0 < (1 - γ)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨mul_nonneg hpos.le (sum_nonneg fun p _ => mul_nonneg (hocc p) (hg _ _).1), ?_⟩
  calc (1 - γ)⁻¹ * ∑ p : S × A, occupancy M γ hM hγ0 hγ1 π hπ ν p * g p.1 p.2
      ≤ (1 - γ)⁻¹ * ∑ p : S × A, occupancy M γ hM hγ0 hγ1 π hπ ν p :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p _ =>
          mul_le_of_le_one_right (hocc p) (hg _ _).2) hpos.le
    _ = (1 - γ)⁻¹ := by rw [hsum, mul_one]

-- The Hedge weights are nonnegative.
private theorem hedgeWeights_nonneg (η H : ℝ) (c : ℕ → Fin k → ℝ) (t : ℕ) (i : Fin k) :
    0 ≤ hedgeWeights η H c t i :=
  div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

-- For at least one feature, the Hedge weights sum to one.
private theorem sum_hedgeWeights (hk : 0 < k) (η H : ℝ) (c : ℕ → Fin k → ℝ) (t : ℕ) :
    ∑ i, hedgeWeights η H c t i = 1 := by
  unfold hedgeWeights Real.softmax
  rw [← Finset.sum_div]
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, mem_univ _⟩).ne'

-- The cost paid by Hedge splits off its last round.
private theorem algCost_append {n : ℕ} (η a b : ℝ) (c : Fin n → ℝ) :
    ∀ (l : List (Fin n → ℝ)) (w : Fin n → ℝ),
      algCost η a b (l ++ [c]) w =
        algCost η a b l w + roundLoss (weights η (l.map (normalizeLoss a b)) w) c
  | [], w => by simp [algCost, weights]
  | d :: l, w => by
      rw [List.cons_append, algCost, algCost, algCost_append η a b c l, List.map_cons, weights]
      ring

-- The total normalized loss of a feature over the first rounds.
private theorem expertLoss_normalize_ofFn {H : ℝ} (c : ℕ → Fin k → ℝ) (T : ℕ) (i : Fin k) :
    expertLoss i ((List.ofFn fun t : Fin T => c t).map (normalizeLoss (-H) H)) =
      ∑ s ∈ range T, (c s i + H) / (2 * H) := by
  simp only [expertLoss, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    normalizeLoss]
  rw [Fin.sum_univ_eq_sum_range (fun s => (c s i - -H) / (H - -H)) T]
  exact sum_congr rfl fun s _ => by ring_nf

-- The total cost of a feature over the first rounds.
private theorem expertLoss_ofFn (c : ℕ → Fin k → ℝ) (T : ℕ) (i : Fin k) :
    expertLoss i (List.ofFn fun t : Fin T => c t) = ∑ s ∈ range T, c s i := by
  simp only [expertLoss, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  exact Fin.sum_univ_eq_sum_range (fun s => c s i) T

-- The cost paid by Hedge on the normalized losses is the sum of the weighted costs.
private theorem algCost_ofFn (η : ℝ) {H : ℝ} (c : ℕ → Fin k → ℝ) (T : ℕ) :
    algCost η (-H) H (List.ofFn fun t : Fin T => c t) (fun _ => 1) =
      ∑ t ∈ range T, ∑ i, hedgeWeights η H c t i * c t i := by
  induction T with
  | zero => simp [algCost]
  | succ T ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [algCost_append, ih, sum_range_succ]
    congr 1
    simp only [roundLoss, total, weights_apply, expertLoss_normalize_ofFn, one_mul,
      hedgeWeights, Real.softmax, Finset.sum_div, div_mul_eq_mul_div]

-- Hedge's regret on the costs, from the tuned bound for costs in `[-H, H]`.
private theorem hedge_regret {H : ℝ} (hH : 0 < H) {T : ℕ} (hT : 0 < T) (c : ℕ → Fin k → ℝ)
    (hc : ∀ t < T, ∀ i, -H ≤ c t i ∧ c t i ≤ H) (i : Fin k) :
    ∑ t ∈ range T, ∑ j, hedgeWeights (√(8 * log k / T)) H c t j * c t j -
        ∑ t ∈ range T, c t i ≤ 2 * H * √(T * log k / 2) := by
  rcases (show k = 1 ∨ 1 < k by have := Fin.pos i; omega) with rfl | hk
  · have hx : ∀ η t j, hedgeWeights η H c t j = 1 := fun η t j => by
      rw [hedgeWeights, Real.softmax, Fin.sum_univ_one, Subsingleton.elim j 0]
      exact div_self (Real.exp_pos _).ne'
    simp only [hx, one_mul, Fin.sum_univ_one, Subsingleton.elim i 0, sub_self]
    simp
  · have h := costRegret_le_sqrt_half (a := -H) (b := H) (by linarith)
      (List.ofFn fun t : Fin T => c t) (fun c' hc' j => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hc'
        exact hc t t.isLt j) (by simpa using hT) hk i
    rw [List.length_ofFn, algCost_ofFn, expertLoss_ofFn] at h
    linarith


/-- **For $0 \le \gamma < 1$ and nonnegative start weights, a mixture of finitely many stationary
policies with nonnegative weights of sum $1$ has the discounted occupancy, and the value for every
reward, of one stationary policy.** Let $M$ be a Markov decision process with a finite set of states
$S$, a finite set of actions $A$ and transition probabilities $P(s, a, s')$, nonnegative and summing
to $1$ over $s'$, let $0 \le \gamma < 1$ and let $\nu \ge 0$ be start weights on $S$. For a
stationary stochastic policy $\pi$ let $d^\pi(s, a) = (1 - \gamma) \sum_{n \ge 0} \gamma^n
\sum_{s_0} \nu(s_0) \Pr_{s_0}(S_n = s, A_n = a)$ be its discounted occupancy from $\nu$, where
$\Pr_{s_0}$ is the law of the states and actions under $\pi$ from $s_0$, and for a reward $g : S
\times A \to \mathbb{R}$ let $V_g(\pi) = \sum_s \nu(s) V(s)$, where $V$ is the unique solution of
$V(s) = \sum_a \pi(a \mid s) (g(s, a) + \gamma \sum_{s'} P(s, a, s') V(s'))$. Let $\rho_j$, for $j$
in a finite set, be stationary stochastic policies and let $q_j \ge 0$ with $\sum_j q_j = 1$. Then
there is a stationary stochastic policy $\sigma$ such that

1. $d^\sigma(s, a) = \sum_j q_j d^{\rho_j}(s, a)$ for every state $s$ and action $a$;
2. $V_g(\sigma) = \sum_j q_j V_g(\rho_j)$ for every reward $g$.

Source: for positive start weights, a consequence of the correspondence between stationary
randomized policies and the feasible solutions of the dual linear program, whose set is convex, in
M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994,
Section 6.9. Derived here: start weights that vanish, with the proof. -/
theorem mixture_is_stationary [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ν : S → ℝ} (hν : ∀ s, 0 ≤ ν s) {ι : Type*} [Fintype ι]
    (ρ : ι → S → A → ℝ) (hρ : ∀ j, IsRowStochastic (ρ j)) {q : ι → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hq1 : ∑ j, q j = 1) :
    ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      (∀ p, occupancy M γ hM hγ0 hγ1 π hπ ν p =
        ∑ j, q j * occupancy M γ hM hγ0 hγ1 (ρ j) (hρ j) ν p) ∧
      ∀ g : S → A → ℝ, rewardValue M γ hM hγ0 hγ1 ν g π hπ =
        ∑ j, q j * rewardValue M γ hM hγ0 hγ1 ν g (ρ j) (hρ j) := by
  have h1γ : (1 - γ) ≠ 0 := (by linarith : (0 : ℝ) < 1 - γ).ne'
  -- the mixture of the rescaled occupancies
  obtain ⟨D, hD⟩ : ∃ D : ι → S × A → ℝ,
      ∀ j p, D j p = occupancy M γ hM hγ0 hγ1 (ρ j) (hρ j) ν p / (1 - γ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : S × A → ℝ, ∀ p, d p = ∑ j, q j * D j p := ⟨_, fun _ => rfl⟩
  have hDj : ∀ j, DiscountedLP.DualFeasible M γ ν (D j) := fun j => by
    have h := DiscountedLP.dualFeasible_occupancy_div hM hγ0 hγ1 (hρ j) hν
    have hfun : D j = fun p => occupancy M γ hM hγ0 hγ1 (ρ j) (hρ j) ν p / (1 - γ) :=
      funext (hD j)
    rw [hfun]
    exact h
  have hd : DiscountedLP.DualFeasible M γ ν d := by
    refine ⟨fun p => by
      rw [hd_def]
      exact sum_nonneg fun j _ => mul_nonneg (hq0 j) ((hDj j).1 p), fun s => ?_⟩
    have e1 : ∑ a, d (s, a) = ∑ j, q j * ∑ a, D j (s, a) := by
      simp only [hd_def, Finset.mul_sum]
      exact Finset.sum_comm
    have e2 : ∑ p, M.prob p.1 p.2 s * d p = ∑ j, q j * ∑ p, M.prob p.1 p.2 s * D j p := by
      simp only [hd_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
    rw [e1, e2, Finset.mul_sum, ← sum_sub_distrib]
    calc ∑ j, (q j * ∑ a, D j (s, a) - γ * (q j * ∑ p, M.prob p.1 p.2 s * D j p))
        = ∑ j, q j * ν s :=
          sum_congr rfl fun j _ => by rw [← (hDj j).2 s]; ring
      _ = ν s := by rw [← sum_mul, hq1, one_mul]
  have hdnn : ∀ p, 0 ≤ d p := hd.1
  -- the policy of the rows of the mixture
  obtain ⟨σ, hσdef⟩ : ∃ σ : S → A → ℝ, ∀ s a, σ s a =
      if ∑ b, d (s, b) = 0 then ∑ j, q j * ρ j s a else d (s, a) / ∑ b, d (s, b) :=
    ⟨_, fun _ _ => rfl⟩
  have hrow0 : ∀ s, ∑ b, d (s, b) = 0 → ∀ a, d (s, a) = 0 := fun s h a =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hdnn (s, b))).1 h a (mem_univ a)
  have hσ : IsRowStochastic σ := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · rw [hσdef]
      split_ifs
      · exact sum_nonneg fun j _ => mul_nonneg (hq0 j) ((hρ j).1 s a)
      · exact div_nonneg (hdnn _) (sum_nonneg fun b _ => hdnn _)
    · by_cases h : ∑ b, d (s, b) = 0
      · simp only [hσdef, h, ↓reduceIte]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (hρ _).2, mul_one, hq1]
      · simp only [hσdef, h, ↓reduceIte]
        rw [← Finset.sum_div, div_self h]
  have hx : ∀ s a, d (s, a) = (∑ b, d (s, b)) * σ s a := fun s a => by
    rw [hσdef]
    split_ifs with h
    · rw [hrow0 s h a, h, zero_mul]
    · field_simp
  have hocc : ∀ p, occupancy M γ hM hγ0 hγ1 σ hσ ν p =
      ∑ j, q j * occupancy M γ hM hγ0 hγ1 (ρ j) (hρ j) ν p := fun p => by
    have h := DiscountedLP.occupancy_div_eq_of_factor hM hγ0 hγ1 hσ hd
      (fun s => ∑ b, d (s, b)) hx p
    rw [div_eq_iff h1γ] at h
    rw [h, hd_def, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [hD]
    field_simp
  refine ⟨σ, hσ, hocc, fun g => ?_⟩
  simp only [rewardValue_eq hM hγ0 hγ1, hocc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring

/-- **For $0 \le \gamma < 1$, a start law, features with values in $[0, 1]$, targets in
$[0, 1/(1 - \gamma)]$ and $T \ge 1$ rounds of the apprentice, if a stationary policy exceeds every
target by at least $c$, then the mean over the rounds of the value of every feature exceeds its
target by at least $c - \varepsilon - (2/(1 - \gamma)) \sqrt{\log k/(2T)}$, and one stationary
policy has the means of the rounds as values.** Let $M$ be a Markov decision process with a finite
set of states $S$, a finite set of actions $A$ and transition probabilities $P(s, a, s')$,
nonnegative and summing to $1$ over $s'$; its rewards are not used. Let $0 \le \gamma < 1$,
$H = 1/(1 - \gamma)$, and let $\nu$ be a start law on $S$. For a reward
$g : S \times A \to \mathbb{R}$ and a stationary stochastic policy $\pi$, with $\pi(a \mid s) \ge 0$
and $\sum_a \pi(a \mid s) = 1$, let $V_g(\pi) = \sum_s \nu(s) V(s)$, where $V$ is the unique
solution of $V(s) = \sum_a \pi(a \mid s) (g(s, a) + \gamma \sum_{s'} P(s, a, s') V(s'))$. Let
$\varphi_1, \dots, \varphi_k$ be features with values in $[0, 1]$, and let
$\mu_i(\pi) = V_{\varphi_i}(\pi)$. Let $\mu^E \in [0, H]^k$. Let $T \ge 1$, let $\varepsilon$ be a
real number, and let $\pi_0, \pi_1, \dots$ be stationary stochastic policies such that, for every
$t < T$ and every stationary stochastic policy $\pi$,
$V_{g_t}(\pi_t) \ge V_{g_t}(\pi) - \varepsilon$, where $g_t = \sum_i x_t(i) \varphi_i$ and

$$x_t(i) = \frac{e^{-\eta L_t(i)}}{\sum_j e^{-\eta L_t(j)}}, \qquad
L_t(i) = \sum_{s < t} \frac{\mu_i(\pi_s) - \mu^E_i + H}{2H}, \qquad \eta = \sqrt{8 \log k / T}.$$

Let $\pi'$ be a stationary stochastic policy and $c$ a real number with
$c \le \mu_j(\pi') - \mu^E_j$ for every $j$. Then:

1. for every feature $i$,
   $\frac{1}{T} \sum_{t < T} \mu_i(\pi_t) - \mu^E_i \ge c - \varepsilon - 2H \sqrt{\log k/(2T)}$;
2. there is a stationary stochastic policy $\sigma$ with
   $V_g(\sigma) = \frac{1}{T} \sum_{t < T} V_g(\pi_t)$ for every reward $g$.

In words: the mean of the run is, up to $\varepsilon + 2H \sqrt{\log k/(2T)}$, at least as far above
$\mu^E$ in its worst feature as any stationary policy is. A mixture of stationary policies has the
values of one stationary policy, so mixtures give no better comparison. For $k = 1$ the last term is
$0$; for $k = 0$ item 1 is empty.

Source: item 1 is, in substance, the guarantee of U. Syed and R. E. Schapire, *A game-theoretic
approach to apprenticeship learning*, Advances in Neural Information Processing Systems 20 (NIPS
2007), for multiplicative weights over the features played against a planner, with the value of the
game between the laws on the features and the mixed policies, which is at least $c$, in place of
$c$. Derived here: the term $\varepsilon + 2H \sqrt{\log k/(2T)}$ for features in $[0, 1]$, with its
proof. For positive start weights, item 2 follows from the correspondence between stationary
randomized policies and the feasible solutions of the dual linear program in M. L. Puterman, *Markov
Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 6.9; for start
weights that vanish it is derived here, with its proof. -/
theorem apprentice_margin {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s) (hν1 : ∑ s, ν s = 1)
    {φ : Fin k → S → A → ℝ} (hφ : ∀ i s a, 0 ≤ φ i s a ∧ φ i s a ≤ 1) {μE : Fin k → ℝ}
    (hμE : ∀ i, 0 ≤ μE i ∧ μE i ≤ (1 - γ)⁻¹) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    {π : ℕ → S → A → ℝ} {hπ : ∀ t, IsRowStochastic (π t)}
    (hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν φ μE T ε π hπ) (π' : S → A → ℝ)
    (hπ' : IsRowStochastic π') {c : ℝ}
    (hc : ∀ j, c ≤ rewardValue M γ hM hγ0 hγ1 ν (φ j) π' hπ' - μE j) :
    (∀ i, c - ε - 2 * (1 - γ)⁻¹ * √(log k / (2 * T)) ≤
      (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν (φ i) (π t) (hπ t)) / T - μE i) ∧
    ∃ (σ : S → A → ℝ) (hσ : IsRowStochastic σ), ∀ g : S → A → ℝ,
      rewardValue M γ hM hγ0 hγ1 ν g σ hσ =
        (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t)) / T := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun i => ?_, ?_⟩
  · have hk : 0 < k := Fin.pos i
    set H := (1 - γ)⁻¹ with hHdef
    have hH : 0 < H := inv_pos.2 (by linarith)
    obtain ⟨cost, hcost⟩ : ∃ cost : ℕ → Fin k → ℝ, cost =
        fun s j => rewardValue M γ hM hγ0 hγ1 ν (φ j) (π s) (hπ s) - μE j := ⟨_, rfl⟩
    have hcostb : ∀ t, ∀ j, -H ≤ cost t j ∧ cost t j ≤ H := fun t j => by
      have hv := rewardValue_mem hM hγ0 hγ1 hν0 hν1 (hπ t) (hφ j)
      rw [hcost]
      constructor <;> linarith [hμE j]
    have hround : ∀ t < T,
        c - ε ≤ ∑ j, hedgeWeights (√(8 * log k / T)) H cost t j * cost t j := by
      intro t ht
      have h := hrun t ht π' hπ'
      rw [← hcost] at h
      simp only at h
      rw [rewardValue_sum, rewardValue_sum] at h
      have hx0 := hedgeWeights_nonneg (√(8 * log k / T)) H cost t
      have hx1 := sum_hedgeWeights hk (√(8 * log k / T)) H cost t
      set x := hedgeWeights (√(8 * log k / T)) H cost t
      calc c - ε = ∑ j, x j * c - ε := by rw [← sum_mul, hx1, one_mul]
        _ ≤ ∑ j, x j * (rewardValue M γ hM hγ0 hγ1 ν (φ j) π' hπ' - μE j) - ε := by
          exact sub_le_sub_right
            (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hx0 j)) ε
        _ ≤ ∑ j, x j * cost t j := by
          simp only [hcost, mul_sub, sum_sub_distrib]
          linarith
    have hreg := hedge_regret hH hT cost (fun t _ j => hcostb t j) i
    have hsum : T * (c - ε) ≤
        ∑ t ∈ range T, ∑ j, hedgeWeights (√(8 * log k / T)) H cost t j * cost t j := by
      calc (T : ℝ) * (c - ε) = ∑ t ∈ range T, (c - ε) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun t ht => hround t (mem_range.1 ht)
    have hsq : √(T * log k / 2) = T * √(log k / (2 * T)) := by
      rw [show (T : ℝ) * log k / 2 = log k / (2 * T) * T ^ 2 by field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hTpos.le, mul_comm]
    have hcs : ∑ t ∈ range T, cost t i =
        (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν (φ i) (π t) (hπ t)) - T * μE i := by
      simp [hcost, sum_sub_distrib]
    rw [le_sub_iff_add_le, le_div_iff₀ hTpos]
    have e : (c - ε - 2 * H * √(log k / (2 * T)) + μE i) * T =
        T * (c - ε) - 2 * H * (T * √(log k / (2 * T))) + T * μE i := by ring
    rw [e, ← hsq]
    linarith
  · obtain ⟨σ, hσ, -, hval⟩ := mixture_is_stationary hM hγ0 hγ1 hν0
      (fun t : Fin T => π t) (fun t => hπ t) (q := fun _ => 1 / T)
      (fun _ => by positivity) (by simp [hTpos.ne'])
    refine ⟨σ, hσ, fun g => ?_⟩
    rw [hval g, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun t => rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t)) T,
      one_div_mul_eq_div]

/-- **For $0 \le \gamma < 1$, a start law, features with values in $[0, 1]$, $T \ge 1$ rounds of the
apprentice against targets in $[0, 1/(1 - \gamma)]$ that differ from the values of a stationary
expert by amounts in $[l, h]$, and every law $w$ on the features, the mean value of the rounds for
the reward $\sum_i w_i \varphi_i$ is at least the value of the expert minus $(\varepsilon + (2/(1 -
\gamma)) \sqrt{\log k/(2T)} + h - l)$, and one stationary policy has the means of the rounds as
values.** Let $M$ be a Markov decision process with a finite set of states $S$, a finite set of
actions $A$ and transition probabilities $P(s, a, s')$, nonnegative and summing to $1$ over $s'$;
its rewards are not used. Let $0 \le \gamma < 1$, $H = 1/(1 - \gamma)$, and let $\nu$ be a start law
on $S$. For a reward $g : S \times A \to \mathbb{R}$ and a stationary stochastic policy $\pi$, with
$\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$, let $V_g(\pi) = \sum_s \nu(s) V(s)$, where $V$
is the unique solution of $V(s) = \sum_a \pi(a \mid s) (g(s, a) + \gamma \sum_{s'} P(s, a, s')
V(s'))$. Let $\varphi_1, \dots, \varphi_k$ be features with values in $[0, 1]$, and let
$\mu_i(\pi) = V_{\varphi_i}(\pi)$. Let $\pi^E$ be a stationary stochastic policy, the expert, and
let $\mu^E \in [0, H]^k$ with $l \le \mu^E_i - \mu_i(\pi^E) \le h$ for every $i$. Let $T \ge 1$, let
$\varepsilon$ be a real number, and let $\pi_0, \pi_1, \dots$ be stationary stochastic policies such
that, for every $t < T$ and every stationary stochastic policy $\pi$, $V_{g_t}(\pi_t) \ge
V_{g_t}(\pi) - \varepsilon$, where $g_t = \sum_i x_t(i) \varphi_i$ and

$$x_t(i) = \frac{e^{-\eta L_t(i)}}{\sum_j e^{-\eta L_t(j)}}, \qquad
L_t(i) = \sum_{s < t} \frac{\mu_i(\pi_s) - \mu^E_i + H}{2H}, \qquad \eta = \sqrt{8 \log k / T}.$$

Let $w$ be a law on the features, $w_i \ge 0$ with $\sum_i w_i = 1$, and
$V_w = V_{\sum_i w_i \varphi_i}$. Then:

1. $\frac{1}{T} \sum_{t < T} V_w(\pi_t)$ is at least
   $V_w(\pi^E) - \varepsilon - 2H \sqrt{\log k/(2T)} - (h - l)$;
2. there is a stationary stochastic policy $\sigma$ with
   $V_g(\sigma) = \frac{1}{T} \sum_{t < T} V_g(\pi_t)$ for every reward $g$.

The law $w$ is chosen after the run: the run does not use it. For differences in $[-\delta, \delta]$
the term $h - l$ is $2\delta$; for differences in $[0, \delta]$ it is $\delta$.

Source: item 1 is, in substance, the guarantee of U. Syed and R. E. Schapire, *A game-theoretic
approach to apprenticeship learning*, Advances in Neural Information Processing Systems 20 (NIPS
2007), which also treats estimated values of the expert. Derived here: the terms $\varepsilon + 2H
\sqrt{\log k/(2T)}$ for features in $[0, 1]$ and $h - l$, with their proofs. For positive start
weights, item 2 follows from the correspondence between stationary randomized policies and the
feasible solutions of the dual linear program in M. L. Puterman, *Markov Decision Processes:
Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 6.9; for start weights that vanish it
is derived here, with its proof. -/
theorem apprentice_with_estimates {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s) (hν1 : ∑ s, ν s = 1)
    {φ : Fin k → S → A → ℝ} (hφ : ∀ i s a, 0 ≤ φ i s a ∧ φ i s a ≤ 1)
    (πE : S → A → ℝ) (hπE : IsRowStochastic πE) {μE : Fin k → ℝ}
    (hμE : ∀ i, 0 ≤ μE i ∧ μE i ≤ (1 - γ)⁻¹) {lo hi : ℝ}
    (herr : ∀ i, lo ≤ μE i - rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE ∧
      μE i - rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE ≤ hi)
    {T : ℕ} (hT : 0 < T) {ε : ℝ} {π : ℕ → S → A → ℝ} {hπ : ∀ t, IsRowStochastic (π t)}
    (hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν φ μE T ε π hπ) (w : Fin k → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) πE hπE - ε -
        2 * (1 - γ)⁻¹ * √(log k / (2 * T)) - (hi - lo) ≤
      (∑ t ∈ range T,
        rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) (π t) (hπ t)) / T ∧
    ∃ (σ : S → A → ℝ) (hσ : IsRowStochastic σ), ∀ g : S → A → ℝ,
      rewardValue M γ hM hγ0 hγ1 ν g σ hσ =
        (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t)) / T := by
  have hm := apprentice_margin hM hγ0 hγ1 hν0 hν1 hφ hμE hT hrun πE hπE (c := -hi)
    (fun j => by linarith [(herr j).2])
  refine ⟨?_, hm.2⟩
  set B := 2 * (1 - γ)⁻¹ * √(log k / (2 * T))
  have hmean : (∑ t ∈ range T,
      rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) (π t) (hπ t)) / T =
      ∑ i, w i * ((∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν (φ i) (π t) (hπ t)) / T) := by
    simp only [rewardValue_sum, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  rw [hmean, rewardValue_sum]
  have e : ∑ i, w i * (rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE - (ε + B + (hi - lo))) =
      ∑ i, w i * rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE - (ε + B + (hi - lo)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  calc ∑ i, w i * rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE - ε - B - (hi - lo)
      = ∑ i, w i * (rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE - (ε + B + (hi - lo))) := by
        rw [e]; ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by linarith [hm.1 i, (herr i).1]) (hw0 i)

/-- **For $0 \le \gamma < 1$, a start law, features with values in $[0, 1]$, $T \ge 1$ rounds of the
apprentice against the values of a stationary expert, and every law $w$ on the features, the mean
value of the rounds for the reward $\sum_i w_i \varphi_i$ is at least the value of the expert minus
$(\varepsilon + (2/(1 - \gamma)) \sqrt{\log k/(2T)})$, and one stationary policy has the means of
the rounds as values.** Let $M$ be a Markov decision process with a finite set of states $S$, a
finite set of actions $A$ and transition probabilities $P(s, a, s')$, nonnegative and summing to $1$
over $s'$; its rewards are not used. Let $0 \le \gamma < 1$, $H = 1/(1 - \gamma)$, and let $\nu$ be
a start law on $S$. For a reward $g : S \times A \to \mathbb{R}$ and a stationary stochastic policy
$\pi$, with $\pi(a \mid s) \ge 0$ and $\sum_a \pi(a \mid s) = 1$, let $V_g(\pi) = \sum_s \nu(s)
V(s)$, where $V$ is the unique solution of $V(s) = \sum_a \pi(a \mid s) (g(s, a) + \gamma \sum_{s'}
P(s, a, s') V(s'))$. Let $\varphi_1, \dots, \varphi_k$ be features with values in $[0, 1]$, and let
$\mu_i(\pi) = V_{\varphi_i}(\pi)$. Let $\pi^E$ be a stationary stochastic policy, the expert, and
let $\mu^E_i = \mu_i(\pi^E)$. Let $T \ge 1$, let $\varepsilon$ be a real number, and let $\pi_0,
\pi_1, \dots$ be stationary stochastic policies such that, for every $t < T$ and every stationary
stochastic policy $\pi$, $V_{g_t}(\pi_t) \ge V_{g_t}(\pi) - \varepsilon$, where $g_t = \sum_i x_t(i)
\varphi_i$ and

$$x_t(i) = \frac{e^{-\eta L_t(i)}}{\sum_j e^{-\eta L_t(j)}}, \qquad
L_t(i) = \sum_{s < t} \frac{\mu_i(\pi_s) - \mu^E_i + H}{2H}, \qquad \eta = \sqrt{8 \log k / T}.$$

Let $w$ be a law on the features, $w_i \ge 0$ with $\sum_i w_i = 1$, and
$V_w = V_{\sum_i w_i \varphi_i}$. Then:

1. $\frac{1}{T} \sum_{t < T} V_w(\pi_t) \ge V_w(\pi^E) - \varepsilon - 2H \sqrt{\log k/(2T)}$;
2. there is a stationary stochastic policy $\sigma$ with
   $V_g(\sigma) = \frac{1}{T} \sum_{t < T} V_g(\pi_t)$ for every reward $g$.

The law $w$ is chosen after the run: the run uses only the values $\mu^E_i$ of the expert, not its
policy and not $w$.

Source: item 1 is, in substance, the guarantee of U. Syed and R. E. Schapire, *A game-theoretic
approach to apprenticeship learning*, Advances in Neural Information Processing Systems 20 (NIPS
2007), for multiplicative weights over the features played against a planner. Derived here: the term
$\varepsilon + 2H \sqrt{\log k/(2T)}$ for features in $[0, 1]$, with its proof. For positive start
weights, item 2 follows from the correspondence between stationary randomized policies and the
feasible solutions of the dual linear program in M. L. Puterman, *Markov Decision Processes:
Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 6.9; for start weights that vanish it
is derived here, with its proof. -/
theorem apprentice_as_good_as_expert {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s) (hν1 : ∑ s, ν s = 1)
    {φ : Fin k → S → A → ℝ} (hφ : ∀ i s a, 0 ≤ φ i s a ∧ φ i s a ≤ 1)
    (πE : S → A → ℝ) (hπE : IsRowStochastic πE) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    {π : ℕ → S → A → ℝ} {hπ : ∀ t, IsRowStochastic (π t)}
    (hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν φ
      (fun i => rewardValue M γ hM hγ0 hγ1 ν (φ i) πE hπE) T ε π hπ)
    (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) πE hπE - ε -
        2 * (1 - γ)⁻¹ * √(log k / (2 * T)) ≤
      (∑ t ∈ range T,
        rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) (π t) (hπ t)) / T ∧
    ∃ (σ : S → A → ℝ) (hσ : IsRowStochastic σ), ∀ g : S → A → ℝ,
      rewardValue M γ hM hγ0 hγ1 ν g σ hσ =
        (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t)) / T := by
  have h := apprentice_with_estimates hM hγ0 hγ1 hν0 hν1 hφ πE hπE
    (fun i => rewardValue_mem hM hγ0 hγ1 hν0 hν1 hπE (hφ i)) (lo := 0) (hi := 0)
    (fun i => by simp) hT hrun w hw0 hw1
  have h1 := h.1
  rw [sub_self, sub_zero] at h1
  exact ⟨h1, h.2⟩

end Cslib.Algorithms.Lean.MarkovDecision.ImitationAsAGame
