/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
import CSLibExt.Algorithms.Lean.MDP.AverageCost
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Average reward: bounds from one Bellman step

For a finite stochastic Markov decision process and any function `h` on the states, one
undiscounted Bellman step bounds the mean reward over every horizon, with no assumption on the
chains. Write `span h = max h - min h`.

* `meanReward_bounds_of_bellman_step`: if a policy's one-step expectation of `r + h(next)` exceeds
  `lo + h` after every history (for a deterministic stationary `σ`: `T_σ h - h ≥ lo`), its mean
  reward over `N ≥ 1` steps is at least `lo - span h / N`; if `T h - h ≤ hi`, the mean reward of
  every history-dependent randomized policy over `N ≥ 1` steps is at most `hi + span h / N`.
* `optimalGain_bounds_of_bellman_step`: if `lo ≤ T h - h ≤ hi`, the optimal gain lies in
  `[lo, hi]`, and a stationary policy that is greedy for `h` up to `ε` loses at most
  `hi - lo + ε` in long-run average reward. Along value iteration `hₙ = Tⁿ h₀`, the minimum of
  `h_{n+1} - hₙ` does not decrease and its maximum does not increase, so once their difference is
  at most `ε`, every greedy policy of every later iterate is within `ε` of the optimal gain.

The finite-horizon bounds come from `HistoryPolicy.exists_mul_add_le_sum_add`, the summation
along trajectories behind `average_cost_verification`.
-/

@[expose] public section

open Filter Topology Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
  {M : MDP S A ℝ}

omit [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A] in
private lemma qValue_one (h : S → ℝ) (s : S) (a : A) :
    qValue M 1 h s a = M.reward s a + ∑ s', M.prob s a s' * h s' := by
  simp [qValue]

-- The `N`-step sum of expected rewards is at least `N lo - span h`.
omit [Nonempty A] in
private lemma sum_ge (hM : M.Stochastic) (π : HistoryPolicy (fun _ : S => (Set.univ : Set A)))
    (s₀ : S) {lo : ℝ} {h : S → ℝ}
    (hstep : ∀ t (x : History S A t), lo + h (History.last t x) ≤
      ∑ a, (π.actionLaw t x a).toReal * qValue M 1 h (History.last t x) a) (N : ℕ) :
    N * lo - (univ.sup' univ_nonempty h - univ.inf' univ_nonempty h) ≤
      ∑ t ∈ range N, π.expectedReward M hM s₀ t := by
  obtain ⟨y, hy⟩ := HistoryPolicy.exists_mul_add_le_sum_add M hM π s₀ (g := lo) (h := h)
    (fun t x ↦ by simpa only [qValue_one] using hstep t x) N
  have h1 : h y ≤ univ.sup' univ_nonempty h := le_sup' h (mem_univ y)
  have h2 : univ.inf' univ_nonempty h ≤ h s₀ := inf'_le h (mem_univ s₀)
  linarith

-- The `N`-step sum of expected rewards is at most `N hi + span h`.
private lemma sum_le (hM : M.Stochastic) {hi : ℝ} {h : S → ℝ}
    (hstep : ∀ s, bellman M 1 h s - h s ≤ hi)
    (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S) (N : ℕ) :
    ∑ t ∈ range N, π.expectedReward M hM s₀ t ≤
      N * hi + (univ.sup' univ_nonempty h - univ.inf' univ_nonempty h) := by
  have hgh : ∀ t (x : History S A t), -hi + -h (History.last t x) ≤
      ∑ a, (π.actionLaw t x a).toReal * ((negMDP M).reward (History.last t x) a +
        ∑ s', (negMDP M).prob (History.last t x) a s' * -h s') := by
    intro t x
    have hq : ∀ a, M.reward (History.last t x) a +
        ∑ s', M.prob (History.last t x) a s' * h s' ≤ hi + h (History.last t x) := fun a ↦ by
      have h1 := le_sup' (qValue M 1 h (History.last t x)) (mem_univ a)
      have h2 := hstep (History.last t x)
      rw [← qValue_one]
      simp only [bellman] at h2
      linarith
    have e : ∀ a, (negMDP M).reward (History.last t x) a +
        ∑ s', (negMDP M).prob (History.last t x) a s' * -h s' =
          -(M.reward (History.last t x) a + ∑ s', M.prob (History.last t x) a s' * h s') :=
      fun a ↦ by simp only [negMDP, mul_neg, sum_neg_distrib, neg_add]
    rw [sum_congr rfl fun a _ ↦ by rw [e a]]
    calc -hi + -h (History.last t x) =
          ∑ a, (π.actionLaw t x a).toReal * -(hi + h (History.last t x)) := by
          rw [← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, one_mul]
          ring
      _ ≤ _ := sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (neg_le_neg (hq a))
          ENNReal.toReal_nonneg
  obtain ⟨y, hy⟩ := HistoryPolicy.exists_mul_add_le_sum_add (negMDP M) (negMDP_stochastic hM)
    π s₀ (g := -hi) (h := fun s ↦ -h s) hgh N
  have hneg : ∑ t ∈ range N, π.expectedReward (negMDP M) (negMDP_stochastic hM) s₀ t =
      -∑ t ∈ range N, π.expectedReward M hM s₀ t := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ ↦ expectedReward_neg hM π s₀ t
  rw [hneg] at hy
  have h1 : h s₀ ≤ univ.sup' univ_nonempty h := le_sup' h (mem_univ s₀)
  have h2 : univ.inf' univ_nonempty h ≤ h y := inf'_le h (mem_univ y)
  linarith

-- Bounds on the `N`-step sum give bounds on the mean reward.
omit [Nonempty S] [Nonempty A] in
private lemma mean_ge {x c lo : ℝ} {N : ℕ} (hN : 1 ≤ N) (h : N * lo - c ≤ x) :
    lo - c / N ≤ x / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

omit [Nonempty S] [Nonempty A] in
private lemma mean_le {x c hi : ℝ} {N : ℕ} (hN : 1 ≤ N) (h : x ≤ N * hi + c) :
    x / N ≤ hi + c / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

-- The expected rewards of a deterministic stationary policy average to its Bellman operator.
omit [DecidableEq S] [Nonempty S] [Nonempty A] in
private lemma sum_ofStationary (σ : S → A) (h : S → ℝ) (t : ℕ) (x : History S A t) :
    ∑ a, ((HistoryPolicy.ofStationary σ).actionLaw t x a).toReal *
      qValue M 1 h (History.last t x) a = policyBellman M 1 σ h (History.last t x) := by
  rw [HistoryPolicy.ofStationary_actionLaw, sum_eq_single (σ (History.last t x))
    (fun a _ ha ↦ by rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul])
    (fun h ↦ absurd (mem_univ _) h), PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  rfl

/-- **For a finite stochastic Markov decision process with nonempty sets of states and actions and
any real function $h$ on the states, one undiscounted Bellman step from $h$ bounds the mean reward
of every policy over every horizon $N \ge 1$, up to the span of $h$ divided by $N$.** Let $S$ and
$A$ be finite nonempty sets of states and actions, with real rewards $r(s, a)$ and transition
probabilities $p(s, a, y) \ge 0$, $\sum_y p(s, a, y) = 1$. A policy chooses, after every history
(the states and actions so far, ending at a current state), a probability law on the actions; for a
policy $\pi$ and a state $s_0$, the mean reward over $N \ge 1$ steps is $\frac1N \sum_{t < N}
\mathbb{E}[r(S_t, A_t)]$ along the process started at $s_0$. Let $h : S \to \mathbb{R}$, let
$\operatorname{span} h = \max_s h(s) - \min_s h(s)$, and for $\sigma : S \to A$ let $T_\sigma h(s) =
r(s, \sigma(s)) + \sum_y p(s, \sigma(s), y)\, h(y)$ and $T h(s) = \max_a \big( r(s, a) + \sum_y p(s,
a, y)\, h(y) \big)$. Then:

1. if a policy $\pi$ and a real $\ell$ satisfy, after every history ending at a state $s$,
   $\ell + h(s) \le \sum_a \pi(a)\, \big( r(s, a) + \sum_y p(s, a, y)\, h(y) \big)$, with $\pi(a)$
   the probability of $a$ after that history, then from every state $s_0$ the mean reward of
   $\pi$ over $N$ steps is at least $\ell - \operatorname{span} h / N$ for every $N \ge 1$, and
   its lower limit as $N \to \infty$ is at least $\ell$;
2. if $\sigma : S \to A$ and $\ell$ satisfy $T_\sigma h(s) - h(s) \ge \ell$ for every $s$, the
   same holds for the policy that plays $\sigma(s)$ in the current state $s$ after every history;
3. if $T h(s) - h(s) \le u$ for every $s$, then for every policy and every $s_0$ the mean reward
   over $N$ steps is at most $u + \operatorname{span} h / N$ for every $N \ge 1$, and its upper
   limit as $N \to \infty$ is at most $u$.

Source: the limit statements of items 2 and 3 are known when $h$ solves $\rho + h = T h$, $\ell =
u = \rho$ and $\sigma$ chooses a maximizing action in $T h$: T. Lattimore and C. Szepesvári, *Bandit
Algorithms*, Cambridge University Press, 2020, §38.2, Theorem 38.2(b), p. 518 (not read;
unverified), and, in cost form and for deterministic Markov policies, *2.997 Decision-Making in
Large-Scale Systems*, Lecture Note 4 (Handout #6), MIT, Spring 2004, §2, Theorem 1 (not read;
unverified). Derived here: the bounds over every finite horizon with $\operatorname{span} h / N$,
and the statements for every $h$, $\ell$ and $u$. -/
theorem meanReward_bounds_of_bellman_step (hM : M.Stochastic) (h : S → ℝ) :
    (∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (lo : ℝ),
      (∀ t (x : History S A t), lo + h (History.last t x) ≤
        ∑ a, (π.actionLaw t x a).toReal * qValue M 1 h (History.last t x) a) →
      ∀ s₀, (∀ N : ℕ, 1 ≤ N → lo - (univ.sup' univ_nonempty h - univ.inf' univ_nonempty h) / N ≤
          meanReward M hM π s₀ N) ∧
        lo ≤ liminf (fun N : ℕ ↦ meanReward M hM π s₀ N) atTop) ∧
    (∀ (σ : S → A) (lo : ℝ), (∀ s, lo ≤ policyBellman M 1 σ h s - h s) → ∀ s₀,
      (∀ N : ℕ, 1 ≤ N → lo - (univ.sup' univ_nonempty h - univ.inf' univ_nonempty h) / N ≤
          meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) ∧
        lo ≤ liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop) ∧
    ∀ hi : ℝ, (∀ s, bellman M 1 h s - h s ≤ hi) →
      ∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) s₀,
        (∀ N : ℕ, 1 ≤ N → meanReward M hM π s₀ N ≤
          hi + (univ.sup' univ_nonempty h - univ.inf' univ_nonempty h) / N) ∧
        upperGain M hM π s₀ ≤ hi := by
  set c := univ.sup' univ_nonempty h - univ.inf' univ_nonempty h with hc
  have ht : Tendsto (fun N : ℕ ↦ c / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have item1 : ∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (lo : ℝ),
      (∀ t (x : History S A t), lo + h (History.last t x) ≤
        ∑ a, (π.actionLaw t x a).toReal * qValue M 1 h (History.last t x) a) →
      ∀ s₀, (∀ N : ℕ, 1 ≤ N → lo - c / N ≤ meanReward M hM π s₀ N) ∧
        lo ≤ liminf (fun N : ℕ ↦ meanReward M hM π s₀ N) atTop := by
    intro π lo hstep s₀
    have hN : ∀ N : ℕ, 1 ≤ N → lo - c / N ≤ meanReward M hM π s₀ N := fun N hN ↦
      mean_ge hN (sum_ge hM π s₀ hstep N)
    refine ⟨hN, le_of_forall_sub_le fun ε hε ↦ le_liminf_of_le ?_ ?_⟩
    · exact (meanReward_bounded hM π s₀).bddAbove.isBoundedUnder_of_range.isCoboundedUnder_ge
    · filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 ht).2 ε hε] with N hN1 hε'
      linarith [hN N hN1]
  refine ⟨item1, fun σ lo hσ s₀ ↦ item1 _ lo (fun t x ↦ ?_) s₀, fun hi hstep π s₀ ↦ ?_⟩
  · rw [sum_ofStationary]
    linarith [hσ (History.last t x)]
  · have hN : ∀ N : ℕ, 1 ≤ N → meanReward M hM π s₀ N ≤ hi + c / N := fun N hN ↦
      mean_le hN (sum_le hM hstep π s₀ N)
    refine ⟨hN, le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le ?_ ?_⟩
    · exact (meanReward_bounded hM π s₀).bddBelow.isBoundedUnder_of_range.isCoboundedUnder_le
    · filter_upwards [eventually_ge_atTop 1, (tendsto_order.1 ht).2 ε hε] with N hN1 hε'
      linarith [hN N hN1]

-- Adding a constant to `h` adds it to `T h`.
omit [DecidableEq S] [Nonempty S] in
private lemma bellman_add_const (hM : M.Stochastic) (v : S → ℝ) (c : ℝ) :
    bellman M 1 (fun s ↦ v s + c) = fun s ↦ bellman M 1 v s + c := by
  funext s
  have hq : ∀ a, qValue M 1 (fun s ↦ v s + c) s a = qValue M 1 v s a + c := fun a ↦ by
    simp only [qValue, one_mul, mul_add, sum_add_distrib, ← sum_mul, hM.2 s a]
    ring
  simp only [bellman, hq]
  apply le_antisymm
  · exact sup'_le _ _ fun a ha ↦ add_le_add_left (le_sup' (qValue M 1 v s) ha) c
  · have : univ.sup' univ_nonempty (qValue M 1 v s) ≤
        univ.sup' univ_nonempty (fun a ↦ qValue M 1 v s a + c) - c :=
      sup'_le _ _ fun a ha ↦ le_sub_iff_add_le.2 (le_sup' (fun a ↦ qValue M 1 v s a + c) ha)
    linarith

/-- **For a finite stochastic Markov decision process with nonempty sets of states and actions, if
one undiscounted Bellman step from a function $h$ on the states raises $h$ by at least $\ell$ and at
most $u$ in every state, then the optimal gain lies in $[\ell, u]$ and a stationary policy greedy
for $h$ up to $\varepsilon$ loses at most $u - \ell + \varepsilon$; along value iteration, the
spread of one step bounds the loss of every greedy policy of a later iterate.** Let $S$ and $A$ be
finite nonempty sets of states and actions, with real rewards $r(s, a)$ and transition probabilities
$p(s, a, y)$ that are nonnegative and sum to $1$ over $y$. For $h : S \to \mathbb{R}$ and $\sigma :
S \to A$ let $T_\sigma h(s) = r(s, \sigma(s)) + \sum_y p(s, \sigma(s), y) h(y)$ and $T h(s) = \max_a
\big( r(s, a) + \sum_y p(s, a, y) h(y) \big)$. A policy chooses a probability law on the actions
after every history. Let the optimal gain $g^*$ be the largest, over the starting states $s_0$, of
the supremum over all policies of the upper limit as $N \to \infty$ of the mean reward over $N$
steps from $s_0$. Then:

1. if $h : S \to \mathbb{R}$ and reals $\ell$, $u$ satisfy $\ell \le T h(s) - h(s) \le u$ for
   every $s$, then $\ell \le g^* \le u$; and for every $\sigma : S \to A$ and $\varepsilon$ with
   $T_\sigma h(s) \ge T h(s) - \varepsilon$ for every $s$, and every $s_0$, $g^*$ minus the lower
   limit of the mean reward over $N$ steps from $s_0$ of the policy that plays $\sigma(s)$ in the
   current state $s$ is at most $u - \ell + \varepsilon$;
2. for $h_0 : S \to \mathbb{R}$, let $h_n = T^n h_0$ and $d_n = h_{n+1} - h_n$. Then
   $n \mapsto \min_s d_n(s)$ is nondecreasing, $n \mapsto \max_s d_n(s)$ is nonincreasing,
   $\min_s d_n(s) \le g^* \le \max_s d_n(s)$ for every $n$, and if
   $\max_s d_n(s) - \min_s d_n(s) \le \varepsilon$, then for every $m \ge n$, every
   $\sigma : S \to A$ with $T_\sigma h_m = T h_m$ and every $s_0$, $g^*$ minus the lower limit of
   the mean reward of $\sigma$ from $s_0$ is at most $\varepsilon$.

Source: the case $\ell = u$ of item 1, where $\ell = g^*$, is in T. Lattimore and C. Szepesvári,
*Bandit Algorithms*, Cambridge University Press, 2020, §38.2, Theorem 38.2(b), p. 518 (not read;
unverified), and, in cost form and over deterministic Markov policies, in *2.997 Decision-Making in
Large-Scale Systems*, Lecture Note 4 (Handout #6), MIT, Spring 2004, §2, Theorem 1 (not read;
unverified). Bounds on the optimal gain by the smallest and the largest of $h_{n+1} - h_n$ along
value iteration, which tighten as $n$ grows, are known from A. R. Odoni, *On finding the maximal
gain for Markov decision processes*, Operations Research 17(5), 857–860, 1969 (not read;
unverified); value iteration with this stopping test in unichain models, where a greedy policy of
the iterate at which the test holds loses at most the spread of that step, is in M. L. Puterman,
*Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 8.5 (not
read; unverified). Derived here: the statements in this form, with no assumption on the chains, the
loss bound of a nearly greedy stationary policy in item 1, and the loss bound of item 2 for every
later iterate. -/
theorem optimalGain_bounds_of_bellman_step (hM : M.Stochastic) :
    (∀ (h : S → ℝ) (lo hi : ℝ), (∀ s, lo ≤ bellman M 1 h s - h s) →
      (∀ s, bellman M 1 h s - h s ≤ hi) →
      lo ≤ optimalGain M hM ∧ optimalGain M hM ≤ hi ∧
      ∀ (σ : S → A) (ε : ℝ), (∀ s, bellman M 1 h s - ε ≤ policyBellman M 1 σ h s) → ∀ s₀,
        optimalGain M hM -
            liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop ≤
          hi - lo + ε) ∧
    ∀ h₀ : S → ℝ,
      let d : ℕ → S → ℝ := fun n s ↦ (bellman M 1)^[n + 1] h₀ s - (bellman M 1)^[n] h₀ s
      Monotone (fun n ↦ univ.inf' univ_nonempty (d n)) ∧
      Antitone (fun n ↦ univ.sup' univ_nonempty (d n)) ∧
      ∀ n, univ.inf' univ_nonempty (d n) ≤ optimalGain M hM ∧
        optimalGain M hM ≤ univ.sup' univ_nonempty (d n) ∧
        ∀ ε, univ.sup' univ_nonempty (d n) - univ.inf' univ_nonempty (d n) ≤ ε →
          ∀ m, n ≤ m → ∀ σ : S → A,
            policyBellman M 1 σ ((bellman M 1)^[m] h₀) = bellman M 1 ((bellman M 1)^[m] h₀) →
            ∀ s₀, optimalGain M hM - liminf (fun N : ℕ ↦
              meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop ≤ ε := by
  have item1 : ∀ (h : S → ℝ) (lo hi : ℝ), (∀ s, lo ≤ bellman M 1 h s - h s) →
      (∀ s, bellman M 1 h s - h s ≤ hi) →
      lo ≤ optimalGain M hM ∧ optimalGain M hM ≤ hi ∧
      ∀ (σ : S → A) (ε : ℝ), (∀ s, bellman M 1 h s - ε ≤ policyBellman M 1 σ h s) → ∀ s₀,
        optimalGain M hM -
            liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop ≤
          hi - lo + ε := by
    intro h lo hi hlo hhi
    obtain ⟨-, h2, h3⟩ := meanReward_bounds_of_bellman_step hM h
    have hub := fun π s₀ ↦ (h3 hi hhi π s₀).2
    set σ₀ := greedy M 1 h
    have hσ₀ : ∀ s, lo ≤ policyBellman M 1 σ₀ h s - h s := fun s ↦ by
      rw [policyBellman_greedy]
      exact hlo s
    have hne : ∀ s₀ : S, Set.Nonempty {g : ℝ | ∃ π : HistoryPolicy
        (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀} := fun s₀ ↦
      ⟨_, HistoryPolicy.ofStationary σ₀, rfl⟩
    have hbdd : ∀ s₀ : S, BddAbove {g : ℝ | ∃ π : HistoryPolicy
        (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀} := fun s₀ ↦
      ⟨hi, fun g ⟨π, hg⟩ ↦ hg ▸ hub π s₀⟩
    have hle : optimalGain M hM ≤ hi :=
      sup'_le _ _ fun s₀ _ ↦ csSup_le (hne s₀) fun g ⟨π, hg⟩ ↦ hg ▸ hub π s₀
    refine ⟨?_, hle, fun σ ε hσ s₀ ↦ ?_⟩
    · obtain ⟨s₀⟩ := ‹Nonempty S›
      have hlim := (h2 σ₀ lo hσ₀ s₀).2
      have hb := meanReward_bounded hM (HistoryPolicy.ofStationary σ₀) s₀
      have hlu : liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ₀) s₀ N)
          atTop ≤ upperGain M hM (HistoryPolicy.ofStationary σ₀) s₀ :=
        liminf_le_limsup hb.bddAbove.isBoundedUnder_of_range
          hb.bddBelow.isBoundedUnder_of_range
      calc lo ≤ upperGain M hM (HistoryPolicy.ofStationary σ₀) s₀ := hlim.trans hlu
        _ ≤ sSup {g : ℝ | ∃ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
            g = upperGain M hM π s₀} := le_csSup (hbdd s₀) ⟨_, rfl⟩
        _ ≤ optimalGain M hM := le_sup' (fun s₀ ↦ sSup {g : ℝ | ∃ π : HistoryPolicy
            (fun _ : S => (Set.univ : Set A)), g = upperGain M hM π s₀}) (mem_univ s₀)
    · have hlim := (h2 σ (lo - ε) (fun s ↦ by linarith [hσ s, hlo s]) s₀).2
      linarith
  refine ⟨item1, fun h₀ ↦ ?_⟩
  intro d
  have hd : ∀ n, bellman M 1 ((bellman M 1)^[n] h₀) = (bellman M 1)^[n + 1] h₀ := fun n ↦
    (Function.iterate_succ_apply' _ _ _).symm
  have hdn : ∀ n s, d n s = bellman M 1 ((bellman M 1)^[n] h₀) s - (bellman M 1)^[n] h₀ s :=
    fun n s ↦ by rw [hd]
  -- One Bellman step carries the bounds of `d n` to `d (n + 1)`.
  have hstep : ∀ n s, univ.inf' univ_nonempty (d n) ≤ d (n + 1) s ∧
      d (n + 1) s ≤ univ.sup' univ_nonempty (d n) := by
    intro n s
    set lo := univ.inf' univ_nonempty (d n)
    set hi := univ.sup' univ_nonempty (d n)
    have hlow : (fun s ↦ (bellman M 1)^[n] h₀ s + lo) ≤ (bellman M 1)^[n + 1] h₀ := fun y ↦ by
      have := inf'_le (d n) (mem_univ y)
      simp only [d] at this
      linarith
    have hupp : (bellman M 1)^[n + 1] h₀ ≤ (fun s ↦ (bellman M 1)^[n] h₀ s + hi) := fun y ↦ by
      have := le_sup' (d n) (mem_univ y)
      simp only [d] at this
      linarith
    have h1 := bellman_mono hM zero_le_one hlow s
    have h2 := bellman_mono hM zero_le_one hupp s
    rw [bellman_add_const hM, hd, hd] at h1 h2
    simp only [d]
    constructor <;> linarith
  have hmono : Monotone (fun n ↦ univ.inf' univ_nonempty (d n)) :=
    monotone_nat_of_le_succ fun n ↦ le_inf' _ _ fun s _ ↦ (hstep n s).1
  have hanti : Antitone (fun n ↦ univ.sup' univ_nonempty (d n)) :=
    antitone_nat_of_succ_le fun n ↦ sup'_le _ _ fun s _ ↦ (hstep n s).2
  refine ⟨hmono, hanti, fun n ↦ ?_⟩
  have hn := item1 ((bellman M 1)^[n] h₀) (univ.inf' univ_nonempty (d n))
    (univ.sup' univ_nonempty (d n)) (fun s ↦ hdn n s ▸ inf'_le (d n) (mem_univ s))
    (fun s ↦ hdn n s ▸ le_sup' (d n) (mem_univ s))
  refine ⟨hn.1, hn.2.1, fun ε hε m hm σ hσ s₀ ↦ ?_⟩
  have hm' := item1 ((bellman M 1)^[m] h₀) (univ.inf' univ_nonempty (d m))
    (univ.sup' univ_nonempty (d m)) (fun s ↦ hdn m s ▸ inf'_le (d m) (mem_univ s))
    (fun s ↦ hdn m s ▸ le_sup' (d m) (mem_univ s))
  have hloss := hm'.2.2 σ 0 (fun s ↦ by rw [hσ]; linarith) s₀
  have h1 := hmono hm
  have h2 := hanti hm
  linarith

end Cslib.Algorithms.Lean.MarkovDecision
