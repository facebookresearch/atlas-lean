/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dropping the discount factor from the policy gradient: separate and shared parameters

The gradient of the discounted value of a policy is the sum over the steps $t$ of $\gamma^t$ times
the mean of the derivative of the log-probability of the action times its discounted action value.
The usual update keeps the discounted action values but drops the factor $\gamma^t$: the states are
weighted by their probability at each step, not by their discounted probability. With the factor
kept, the update is the gradient (the policy gradient theorem). What does the update without it
follow? The page is about the expected update, not about its variance.

* For a finite discounted decision process with separate parameters per state, the update with any
  nonnegative state weights, for instance the expected numbers of visits within a horizon, is still
  an ascent direction of the discounted value: its derivative along the update is
  $(1 - \gamma)^{-1} \sum_s w(s) d_\gamma(s) \|v_s\|^2 \ge 0$, zero included. It is positive
  exactly when some state with a positive weight that is reached has $v_s \ne 0$, and with positive
  weights on the reached states the zeros of the update are stationary points of the value.
* With a parameter shared by several states, following the update can lead to the worst policy: in
  an episode of two steps where the value is $-p$ for every discount, $\gamma = 1$ included, the
  update is $3 - 4\gamma$, positive for $\gamma < 3/4$, and projected steps along it reach the
  probability $1$, the worst among $p \in [0, 1]$.

## Main results

* `separate_parameters_ascent`: separate parameters, any nonnegative state weights.
* `shared_parameter_worst`: a shared parameter and the worst policy.

## Implementation notes

The first result is stated for the processes, values, action values and occupancies of
`CSLibExt.Algorithms.Lean.MDP.PolicyGradient` and
`CSLibExt.Algorithms.Lean.MDP.PerformanceDifference`. For the second, a two-step episode is
`TwoStep`, with the rewards `r0` and `r1` and the actions $0$ and $1$ written `false` and `true`;
`bern p` gives the probabilities of the two actions, `firstQ` the discounted action values of the
first action, `value` the discounted value and `forgetfulUpdate` the update without the factor
$\gamma^t$, all for the shared parameter $p$. The example is `sharedEpisode`, and `climb` makes the
projected steps.

* The policy gradient theorem gives the derivative
  $(1 - \gamma)^{-1} \sum_s d_\gamma(s) \langle v_s, \cdot \rangle$. Along the update, the
  orthogonality of the states leaves $\sum_s w(s) d_\gamma(s) \|v_s\|^2$; if the update is $0$, its
  inner product with $v_s$, which is $w(s) \|v_s\|^2$, vanishes, so $v_s = 0$ on the reached states.
* In the example the value and the update are computed directly, and the projected steps along a
  constant positive direction are $\min(1, p_0 + k \alpha c)$.

## References

* C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*, International Conference on
  Autonomous Agents and Multiagent Systems (AAMAS) 2020 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.DiscountForgottenPolicyGradient

open Finset

/-! ### Separate parameters: an ascent direction -/

section Separate

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A F : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {M : MDP S A ℝ} {γ : ℝ}

/-- **With separate parameters per state, the update with any nonnegative state weights is still an
ascent direction of the discounted value, and with positive weights on the reached states it
vanishes only where the gradient does.** Let $M$ be a decision process with a finite set of states
$S$, a finite set of actions $A$, real rewards and stochastic transitions, let $0 \le \gamma < 1$
and let $\mu \ge 0$ be weights on the initial states. Let $\pi_t$ be stochastic policies depending
on a parameter $t$ in a real inner product space, and let
$J(t) = \sum_{s_0} \mu(s_0) V^{\pi_t}(s_0)$ be the discounted value. At a parameter $x$, let every
probability $\pi_t(a \mid s)$ have a gradient $G(s, a)$, and let the parameters be separate per
state: the gradients of different states are orthogonal. Let $Q(s, a)$ be the discounted action
values of $\pi_x$, $v_s = \sum_a Q(s, a) G(s, a)$, and
$d_\gamma(s) = \sum_{s_0} \mu(s_0) d_{s_0}(s)$, where
$d_{s_0}(s) = (1 - \gamma) \sum_t \gamma^t \Pr(s_t = s \mid s_0)$ is the discounted occupancy of
$\pi_x$; a state $s$ is reached when $d_\gamma(s) > 0$. For nonnegative weights $w(s)$ on the
states, for instance the expected numbers of visits of the states within a horizon, let
$u = \sum_s w(s) v_s$ be the update. Then:

1. the derivative of $J$ at $x$ along $u$ is $(1 - \gamma)^{-1} \sum_s w(s) d_\gamma(s) \|v_s\|^2$;
2. so it is nonnegative: $u$ is an ascent direction, in the sense of a nonnegative derivative, zero
   included;
3. it is positive exactly when some state $s$ has $w(s) > 0$, $d_\gamma(s) > 0$ and $v_s \ne 0$;
4. if $w(s) > 0$ for every reached state and $u = 0$, then the derivative of $J$ at $x$ is $0$: the
   zeros of the update are stationary points of the value.

Source: derived here. Background: C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*,
International Conference on Autonomous Agents and Multiagent Systems (AAMAS) 2020 (not read;
unverified). -/
theorem separate_parameters_ascent (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) {π : F → StochasticPolicy S A} {x : F} {G : S → A → F}
    (hG : ∀ s a, HasFDerivAt (fun t => (π t).prob s a) (innerSL ℝ (G s a)) x)
    (horth : ∀ s s', s ≠ s' → ∀ a a', inner ℝ (G s a) (G s' a') = 0) {w : S → ℝ}
    (hw : ∀ s, 0 ≤ w s) :
    fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x
        (∑ s, w s • ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a) =
      (1 - γ)⁻¹ * ∑ s, w s * (∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s) *
        ‖∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a‖ ^ 2 ∧
    0 ≤ fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x
        (∑ s, w s • ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a) ∧
    (0 < fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x
        (∑ s, w s • ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a) ↔
      ∃ s, 0 < w s ∧ 0 < ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s ∧
        ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a ≠ 0) ∧
    ((∀ s, 0 < ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s → 0 < w s) →
      ∑ s, w s • ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a = 0 →
      fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x = 0) := by
  set v : S → F := fun s => ∑ a, stochQValue hM hγ0 hγ1 (π x) s a • G s a with hv
  set c : S → ℝ := fun s => ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (π x) s₀ s with hc
  have h := hasFDerivAt_policyObjective hM hγ0 hγ1 μ (D := fun s a => innerSL ℝ (G s a)) hG
  have hc0 : ∀ s, 0 ≤ c s := fun s =>
    sum_nonneg fun s₀ _ => mul_nonneg (hμ s₀) (occupancy_nonneg hM hγ0 hγ1 _ s₀ s)
  have hγ' : 0 < (1 - γ)⁻¹ := inv_pos.mpr (by linarith)
  -- the vectors of different states are orthogonal
  have hvorth : ∀ s s', s ≠ s' → inner ℝ (v s) (v s') = 0 := by
    intro s s' hss'
    simp only [hv, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      horth s s' hss', mul_zero, sum_const_zero]
  have hinner : ∀ s, inner ℝ (v s) (∑ s', w s' • v s') = w s * ‖v s‖ ^ 2 := by
    intro s
    rw [inner_sum, sum_eq_single s (fun s' _ hs' => by
      rw [real_inner_smul_right, hvorth s s' (Ne.symm hs'), mul_zero]) (by simp),
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  -- the derivative against a vector `y`
  have happly : ∀ y : F, fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x y =
      (1 - γ)⁻¹ * ∑ s, c s * inner ℝ (v s) y := by
    intro y
    rw [h.fderiv]
    simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    congr 1
    simp only [hv, sum_inner, real_inner_smul_left]
  have heq : fderiv ℝ (fun t => policyObjective hM hγ0 hγ1 μ (π t)) x (∑ s', w s' • v s') =
      (1 - γ)⁻¹ * ∑ s, w s * c s * ‖v s‖ ^ 2 := by
    rw [happly]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [hinner]
    ring
  have hT0 : ∀ s, 0 ≤ w s * c s * ‖v s‖ ^ 2 := fun s =>
    mul_nonneg (mul_nonneg (hw s) (hc0 s)) (sq_nonneg _)
  have hT : ∀ s, 0 < w s * c s * ‖v s‖ ^ 2 ↔ 0 < w s ∧ 0 < c s ∧ v s ≠ 0 := by
    intro s
    constructor
    · intro hpos
      refine ⟨lt_of_le_of_ne (hw s) fun h0 => ?_, lt_of_le_of_ne (hc0 s) fun h0 => ?_,
        fun h0 => ?_⟩
      · rw [← h0] at hpos
        simp at hpos
      · rw [← h0] at hpos
        simp at hpos
      · rw [h0] at hpos
        simp at hpos
    · rintro ⟨h1, h2, h3⟩
      exact mul_pos (mul_pos h1 h2) (pow_pos (norm_pos_iff.mpr h3) 2)
  refine ⟨heq, ?_, ?_, fun hpos hu => ?_⟩
  · rw [heq]
    exact mul_nonneg hγ'.le (sum_nonneg fun s _ => hT0 s)
  · rw [heq, mul_pos_iff_of_pos_left hγ', sum_pos_iff_of_nonneg fun s _ => hT0 s]
    simp only [mem_univ, true_and, hT]
    exact Iff.rfl
  · -- the vectors of the reached states vanish
    have hvs : ∀ s, 0 < c s → v s = 0 := by
      intro s hcs
      have h1 := hinner s
      rw [hu, inner_zero_right] at h1
      have h2 : ‖v s‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp h1.symm with h3 | h3
        · exact absurd h3 (hpos s hcs).ne'
        · exact h3
      exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h2)
    ext y
    rw [happly, zero_apply]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun s _ => ?_)
    rcases (hc0 s).lt_or_eq with hlt | h0
    · rw [hvs s hlt, inner_zero_left, mul_zero]
    · rw [← h0, zero_mul]

end Separate

/-! ### A shared parameter: the worst policy -/

-- An episode of two steps with two actions, `false` and `true`, at each step: the reward `r0 a0`
-- of the first action, and the reward `r1 a0 a1` at the second step, after the first action `a0`
-- and the second action `a1`.
@[nolint docBlame]
structure TwoStep where
  /-- The reward of the first action. -/
  r0 : Bool → ℝ
  /-- The reward at the second step, after the first and the second actions. -/
  r1 : Bool → Bool → ℝ

-- The probability of the action `b` when the action `true` has probability `p`.
@[nolint docBlame]
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

-- The discounted action value of the first action `a0` when the second action is `true` with
-- probability `p`.
@[nolint docBlame]
noncomputable def firstQ (M : TwoStep) (γ p : ℝ) (a0 : Bool) : ℝ :=
  M.r0 a0 + γ * ∑ a1, bern p a1 * M.r1 a0 a1

-- The discounted value when the action `true` has probability `p` at both steps.
@[nolint docBlame]
noncomputable def value (M : TwoStep) (γ p : ℝ) : ℝ :=
  ∑ a0, bern p a0 * firstQ M γ p a0

-- The usual update without the factor `γ ^ t`, for the parameter `p`: at each step the sum over
-- the actions of the derivative of their probability, `1` for `true` and `-1` for `false`, times
-- their discounted action value, weighted by the probability of the state.
@[nolint docBlame]
noncomputable def forgetfulUpdate (M : TwoStep) (γ p : ℝ) : ℝ :=
  (firstQ M γ p true - firstQ M γ p false) + ∑ a0, bern p a0 * (M.r1 a0 true - M.r1 a0 false)

-- The episode of the example: the first action `true` gives `-1` at once and `-4` at the second
-- step; at the second step the action `true` gives `4`; every other reward is `0`.
@[nolint docBlame]
def sharedEpisode : TwoStep where
  r0 a0 := if a0 then -1 else 0
  r1 a0 a1 := (if a0 then -4 else 0) + (if a1 then 4 else 0)

-- Projected steps along a direction `g`: `p₀`, then `p_{k+1} = min 1 (p_k + α g(p_k))`.
@[nolint docBlame]
noncomputable def climb (g : ℝ → ℝ) (α p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | k + 1 => min 1 (climb g α p₀ k + α * g (climb g α p₀ k))

-- Projected steps along a constant positive direction reach `1` and stay there.
private theorem climb_const {c α p₀ : ℝ} (hc : 0 < c) (hα : 0 < α) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    ∃ K : ℕ, ∀ k, K ≤ k → climb (fun _ => c) α p₀ k = 1 := by
  have hac : 0 < α * c := mul_pos hα hc
  have hform : ∀ k : ℕ, climb (fun _ => c) α p₀ k = min 1 (p₀ + k * (α * c)) := by
    intro k
    induction k with
    | zero => simp [climb, hp₁]
    | succ k ih =>
      rw [climb, ih]
      push_cast
      by_cases h : p₀ + k * (α * c) ≤ 1
      · rw [min_eq_right h]
        ring_nf
      · push Not at h
        rw [min_eq_left h.le, min_eq_left (by linarith), min_eq_left (by nlinarith)]
  refine ⟨⌈1 / (α * c)⌉₊, fun k hk => ?_⟩
  rw [hform, min_eq_left]
  have h1 : 1 / (α * c) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  rw [div_le_iff₀ hac] at h1
  linarith

/-- **With a shared parameter, following the update can lead to the policy that is the worst for
every discount: for $\gamma < 3/4$ the projected steps reach it.** An episode has two steps, with
the actions $0$ and $1$ at each step: the first action $a$ gives the reward $r_0(a)$, and the
second action $b$, taken after $a$, gives the reward $r_1(a, b)$. One real parameter $p$ is the
probability of the action $1$ at both steps, so that $\pi(1) = p$ and $\pi(0) = 1 - p$ have the
derivatives $1$ and $-1$. For a discount $\gamma$, the discounted action value of the first action
$a$ is $Q_\gamma(a) = r_0(a) + \gamma \sum_b \pi(b) r_1(a, b)$, that of the second action $b$ after
$a$ is $r_1(a, b)$, and the discounted value is $J_\gamma(p) = \sum_a \pi(a) Q_\gamma(a)$. The
usual update sums, over the two steps, the derivatives of the probabilities of the actions times
their discounted action values, with each state weighted by its probability but without the factor
$\gamma^t$:
$$g(p) = Q_\gamma(1) - Q_\gamma(0) + \sum_a \pi(a) \bigl(r_1(a, 1) - r_1(a, 0)\bigr).$$
Take the episode in which the first action $1$ gives $-1$ at once and $-4$ at the second step, the
second action $1$ gives $4$, and every other reward is $0$. After the first action $1$ the second
step gives $4p - 4$ on average, and after the first action $0$ it gives $4p$, so it gives
$p(4p - 4) + (1 - p) 4p = 0$ on average, and the discount multiplies zero. Then, for every real
$\gamma$, the undiscounted case $\gamma = 1$ included:

1. the value is $J_\gamma(p) = -p$;
2. so $J_\gamma(1) \le J_\gamma(p)$ for every $p \le 1$: the probability $1$ is the worst among the
   probabilities $p \in [0, 1]$;
3. the derivative of $J_\gamma$ is $-1$ at every $p$;
4. the update is $g(p) = 3 - 4\gamma$ at every $p$;
5. for $\gamma < 3/4$, every step size $\alpha > 0$ and every start $p_0 \in [0, 1]$, the projected
   steps $p_{k+1} = \min(1, p_k + \alpha g(p_k))$ along the update reach $1$ after finitely many
   steps and stay there.

Source: derived here. Background: C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*,
International Conference on Autonomous Agents and Multiagent Systems (AAMAS) 2020 (not read;
unverified). -/
theorem shared_parameter_worst (γ : ℝ) :
    (∀ p : ℝ, value sharedEpisode γ p = -p) ∧
    (∀ p : ℝ, p ≤ 1 → value sharedEpisode γ 1 ≤ value sharedEpisode γ p) ∧
    (∀ p : ℝ, HasDerivAt (value sharedEpisode γ) (-1) p) ∧
    (∀ p : ℝ, forgetfulUpdate sharedEpisode γ p = 3 - 4 * γ) ∧
    (γ < 3 / 4 → ∀ α : ℝ, 0 < α → ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ ≤ 1 → ∃ K : ℕ, ∀ k, K ≤ k →
      climb (forgetfulUpdate sharedEpisode γ) α p₀ k = 1) := by
  have hval : ∀ p : ℝ, value sharedEpisode γ p = -p := by
    intro p
    simp [value, firstQ, sharedEpisode, bern]
    ring
  have hupd : ∀ p : ℝ, forgetfulUpdate sharedEpisode γ p = 3 - 4 * γ := by
    intro p
    simp [forgetfulUpdate, firstQ, sharedEpisode, bern]
    ring
  refine ⟨hval, fun p hp => ?_, fun p => ?_, hupd, fun hγ α hα p₀ hp₀ hp₁ => ?_⟩
  · rw [hval, hval]
    linarith
  · rw [funext hval]
    exact (hasDerivAt_id p).neg
  · rw [funext hupd]
    exact climb_const (by linarith) hα hp₀ hp₁

end Cslib.MachineLearning.DiscountForgottenPolicyGradient
