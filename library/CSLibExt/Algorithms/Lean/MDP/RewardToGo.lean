/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# REINFORCE with rewards-to-go

Let a finite Markov decision process with rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$ be controlled for $H$ steps from a state $s_0$ by a stationary stochastic policy
$\pi_\theta$ that depends on a parameter $\theta$ in a real Hilbert space, and let
$J(\theta) = \mathbb{E}[\sum_{t<H} \gamma^t r(s_t, a_t)]$. At a parameter where every action
probability is differentiable, the REINFORCE estimate
$G_0 \sum_t \nabla \log \pi_\theta(a_t \mid s_t)$, with $G_0 = \sum_{k<H} \gamma^k r(s_k, a_k)$,
has expectation $\nabla J(\theta)$. The score $\nabla \log \pi_\theta(a_t \mid s_t)$ has mean zero
given the history before $a_t$, so the rewards earned before time $t$ can be dropped from its
weight and a function of the time and the state can be subtracted: the reward-to-go estimate
$\sum_t (G_t - b(t, s_t)) \nabla \log \pi_\theta(a_t \mid s_t)$, with
$G_t = \sum_{t \le k < H} \gamma^k r(s_k, a_k)$, has the same expectation.

The first statement is the finite-horizon, trajectory form of the policy gradient theorem that the
module on policy gradients proves for the discounted infinite-horizon objective; for horizon $1$ it
is the score-function identity for the gradient of an expectation, applied to the first action.

## Implementation notes

The trajectory law is that of the policy read as a history-dependent policy, on the histories
$(s_0, a_0, \dots, s_H)$; the estimates read a history as its sequences of states and actions. Times
are counted from $0$, and the discount of a reward is counted from time $0$, so that the
reward-to-go is unbiased for every real $\gamma$. No action probability needs to be positive: where
$\pi_\theta(a \mid s) = 0$, the parameter $\theta$ minimizes
$\theta' \mapsto \pi_{\theta'}(a \mid s)$, so the derivative of that probability vanishes, and
$\nabla \pi_\theta(a \mid s) = \pi_\theta(a \mid s) \nabla \log \pi_\theta(a \mid s)$ holds for
every action.

## References

* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist
  reinforcement learning*, Machine Learning 8 (1992), 229–256 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.RewardToGo

open Finset InnerProductSpace
open scoped Gradient

universe u

variable {S A : Type u} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-! ### States, actions and scores -/

-- The state `s_t` of a history `(s_0, a_0, …, s_n)`, for `t ≤ n`.
@[nolint docBlame]
def stateAt (n : ℕ) (h : History S A n) (t : Fin (n + 1)) : S :=
  ((History.pathEquiv S A n).symm h).1 t

-- The action `a_t` of a history `(s_0, a_0, …, s_n)`, for `t < n`.
@[nolint docBlame]
def actionAt (n : ℕ) (h : History S A n) (t : Fin n) : A :=
  ((History.pathEquiv S A n).symm h).2 t

/-- **Score of a parameterized stochastic policy.** Let $S$ and $A$ be sets of states and actions,
$E$ a real Hilbert space and $\theta \mapsto \pi_\theta$ a family of stationary stochastic policies
indexed by $E$, with probabilities $\pi_\theta(a \mid s)$. The score of $\pi$ at $\theta \in E$ is

$$\psi_\theta(s, a) = \nabla_\theta \log \pi_\theta(a \mid s) \in E,$$

the gradient at $\theta$ of $\theta' \mapsto \log \pi_{\theta'}(a \mid s)$, where $\log$ is the
natural logarithm with $\log 0 = 0$, and the gradient is $0$ where the function is not
differentiable.

Source: introduced here. Background: R. J. Williams, *Simple statistical gradient-following
algorithms for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not
read; unverified). -/
noncomputable def score (π : E → StochasticPolicy S A) (θ : E) (s : S) (a : A) : E :=
  ∇ (fun θ' => Real.log ((π θ').prob s a)) θ

/-- **REINFORCE estimate.** Let $M$ be a Markov decision process with states $S$, actions $A$ and
rewards $r(s, a)$, let $E$ be a real Hilbert space, $\theta \mapsto \pi_\theta$ a family of
stationary stochastic policies indexed by $E$, $\theta \in E$ and $\gamma$ a real number. For a
history $(s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$ transitions, the REINFORCE estimate is

$$G_0 \sum_{t=0}^{n-1} \psi_\theta(s_t, a_t), \qquad G_0 = \sum_{k=0}^{n-1} \gamma^k r(s_k, a_k),$$

where $\psi_\theta(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$ is the score of the policy.

Source: introduced here. Background: R. J. Williams, *Simple statistical gradient-following
algorithms for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not
read; unverified). -/
noncomputable def reinforceEstimate (M : MDP S A ℝ) (γ : ℝ) (π : E → StochasticPolicy S A) (θ : E)
    (n : ℕ) (h : History S A n) : E :=
  History.discountedReturn M γ n h •
    ∑ t : Fin n, score π θ (stateAt n h t.castSucc) (actionAt n h t)

/-- **Reward-to-go estimate with a baseline.** Let $M$ be a Markov decision process with states $S$,
actions $A$ and rewards $r(s, a)$, let $E$ be a real Hilbert space, $\theta \mapsto \pi_\theta$ a
family of stationary stochastic policies indexed by $E$, $\theta \in E$, $\gamma$ a real number and
$b : \mathbb{N} \times S \to \mathbb{R}$ a baseline. For a history
$(s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$ transitions, the reward-to-go estimate is

$$\sum_{t=0}^{n-1} \bigl(G_t - b(t, s_t)\bigr)\, \psi_\theta(s_t, a_t), \qquad
G_t = \sum_{k=t}^{n-1} \gamma^k r(s_k, a_k),$$

where $\psi_\theta(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$ is the score of the policy.

Source: introduced here. Background: R. J. Williams, *Simple statistical gradient-following
algorithms for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not
read; unverified). -/
noncomputable def rewardToGoEstimate (M : MDP S A ℝ) (γ : ℝ) (b : ℕ → S → ℝ)
    (π : E → StochasticPolicy S A) (θ : E) (n : ℕ) (h : History S A n) : E :=
  ∑ t : Fin n, ((∑ k : Fin n, if t ≤ k then
      γ ^ (k : ℕ) * M.reward (stateAt n h k.castSucc) (actionAt n h k) else 0) -
    b t (stateAt n h t.castSucc)) • score π θ (stateAt n h t.castSucc) (actionAt n h t)

section Snoc

variable {n : ℕ} (h : History S A n) (a : A) (s : S)

-- Appending a transition does not change the earlier states.
theorem stateAt_castSucc (t : Fin (n + 1)) :
    stateAt (n + 1) ((h, a, s) : History S A (n + 1)) t.castSucc = stateAt n h t := by
  simp [stateAt, History.pathEquiv]

-- Appending a transition does not change the earlier actions.
theorem actionAt_castSucc (t : Fin n) :
    actionAt (n + 1) ((h, a, s) : History S A (n + 1)) t.castSucc = actionAt n h t := by
  simp [actionAt, History.pathEquiv]

-- The last action of a history with one more transition is the appended action.
theorem actionAt_last : actionAt (n + 1) ((h, a, s) : History S A (n + 1)) (Fin.last n) = a := by
  simp [actionAt, History.pathEquiv]

-- The state at the last time of a history is its last state.
theorem stateAt_last : stateAt n h (Fin.last n) = History.last n h := by
  conv_rhs => rw [← (History.pathEquiv S A n).apply_symm_apply h]
  rw [History.last_pathEquiv]
  rfl

-- A sum over the steps of a history with one more transition.
theorem sum_snoc {M' : Type*} [AddCommMonoid M'] (f : S → A → M') :
    ∑ t : Fin (n + 1), f (stateAt (n + 1) ((h, a, s) : History S A (n + 1)) t.castSucc)
        (actionAt (n + 1) ((h, a, s) : History S A (n + 1)) t) =
      ∑ t : Fin n, f (stateAt n h t.castSucc) (actionAt n h t) + f (History.last n h) a := by
  rw [Fin.sum_univ_castSucc]
  simp only [stateAt_castSucc, actionAt_castSucc, actionAt_last, stateAt_last]

end Snoc

/-! ### The gradient of the value -/

variable (M : MDP S A ℝ) (π : E → StochasticPolicy S A) {θ : E}

-- The derivative of an action probability, written with the score. Where the probability is `0`,
-- `θ` minimizes it, so its derivative is `0`.
theorem hasFDerivAt_prob (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ) (s : S)
    (a : A) :
    HasFDerivAt (fun θ' => (π θ').prob s a) ((π θ).prob s a • toDual ℝ E (score π θ s a)) θ := by
  have h1 := (hd s a).hasFDerivAt
  rcases ((π θ).prob_nonneg s a).eq_or_lt with h0 | hp
  · have hmin : IsLocalMin (fun θ' => (π θ').prob s a) θ :=
      Filter.Eventually.of_forall fun θ' => by
        change (π θ).prob s a ≤ (π θ').prob s a
        rw [← h0]
        exact (π θ').prob_nonneg s a
    rwa [← h0, zero_smul, ← hmin.hasFDerivAt_eq_zero h1]
  rw [score, gradient, LinearIsometryEquiv.apply_symm_apply, (h1.log hp.ne').fderiv,
    smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  exact h1

-- Appending a transition to a history.
theorem rewardToGoEstimate_succ (γ : ℝ) (b : ℕ → S → ℝ) {n : ℕ} (h : History S A n) (a : A)
    (s : S) :
    rewardToGoEstimate M γ b π θ (n + 1) ((h, a, s) : History S A (n + 1)) =
      rewardToGoEstimate M γ b π θ n h +
        (γ ^ n * M.reward (History.last n h) a) •
          (∑ t : Fin n, score π θ (stateAt n h t.castSucc) (actionAt n h t) +
            score π θ (History.last n h) a) -
        b n (History.last n h) • score π θ (History.last n h) a := by
  unfold rewardToGoEstimate
  simp only [Fin.sum_univ_castSucc (n := n), Fin.castSucc_le_castSucc_iff, stateAt_castSucc,
    actionAt_castSucc, actionAt_last, stateAt_last, Fin.val_castSucc, Fin.val_last,
    (Fin.castSucc_lt_last _).le, not_le.2 (Fin.castSucc_lt_last _), le_refl, ite_true, ite_false,
    zero_add, sum_const_zero]
  simp only [add_sub_right_comm _ (γ ^ n * _), add_smul, sum_add_distrib, ← smul_sum, smul_add,
    sub_smul]
  abel

variable [Fintype A]

-- The score has mean zero under the action law of the policy: it is the derivative of the total
-- probability, which is `1`.
theorem sum_prob_smul_score (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s : S) : ∑ a, (π θ).prob s a • score π θ s a = 0 := by
  have h := HasFDerivAt.fun_sum (u := univ) fun a _ => hasFDerivAt_prob π hd s a
  simp only [StochasticPolicy.sum_prob] at h
  rw [← (toDual ℝ E).map_eq_zero_iff, map_sum]
  simp only [map_smul]
  exact h.unique (hasFDerivAt_const 1 θ)

variable [Fintype S] [DecidableEq S] (hM : M.Stochastic)

-- The derivative of the mass of a history: the mass times the sum of the scores along it.
theorem hasFDerivAt_law_toReal (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s₀ : S) :
    ∀ (n : ℕ) (h : History S A n),
      HasFDerivAt (fun θ' => (HistoryPolicy.law M hM (π θ').toHistoryPolicy s₀ n h).toReal)
        ((HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal •
          toDual ℝ E (∑ t : Fin n, score π θ (stateAt n h t.castSucc) (actionAt n h t))) θ
  | 0, h => by
    have hc : (fun θ' => (HistoryPolicy.law M hM (π θ').toHistoryPolicy s₀ 0 h).toReal) =
        fun _ => if History.origin 0 h = s₀ then 1 else 0 := by
      funext θ'
      rw [HistoryPolicy.law_toReal_apply]
      simp [HistoryPolicy.weight, HistoryPolicy.factors]
    rw [hc]
    simpa using hasFDerivAt_const (if History.origin 0 h = s₀ then (1 : ℝ) else 0) θ
  | n + 1, ⟨h, a, s⟩ => by
    have hc : (fun θ' =>
        (HistoryPolicy.law M hM (π θ').toHistoryPolicy s₀ (n + 1) (h, a, s)).toReal) =
        fun θ' => (HistoryPolicy.law M hM (π θ').toHistoryPolicy s₀ n h).toReal *
          (π θ').prob (History.last n h) a * M.prob (History.last n h) a s := by
      funext θ'
      rw [HistoryPolicy.law_toReal_apply_succ, StochasticPolicy.toHistoryPolicy_actionLaw_toReal]
    rw [hc, HistoryPolicy.law_toReal_apply_succ, StochasticPolicy.toHistoryPolicy_actionLaw_toReal,
      sum_snoc]
    refine (((hasFDerivAt_law_toReal hd s₀ n h).mul
      (hasFDerivAt_prob π hd _ a)).mul_const _).congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, map_add,
      smul_eq_mul]
    ring

/-- **REINFORCE gives the policy gradient.** Let $M$ be a Markov decision process with finitely many
states $S$ and actions $A$, rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that
are nonnegative and sum to $1$ over $s'$, let $E$ be a real Hilbert space,
$\theta \mapsto \pi_\theta$ a family of stationary stochastic policies indexed by $E$ and $s_0$ a
state, and let $\theta \in E$ be such that, for all $s$ and $a$,
$\theta' \mapsto \pi_{\theta'}(a \mid s)$ is differentiable at $\theta$. Write
$\psi(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$, with the natural logarithm, and
$p_{\theta, n}$ for the law of the histories $h = (s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$
transitions from $s_0$, which gives $h$ the mass
$\prod_{t<n} \pi_\theta(a_t \mid s_t)\, P(s_{t+1} \mid s_t, a_t)$. For a real number $\gamma$ and an
integer $H \ge 0$, the $H$-step discounted value
$J(\theta') = \sum_h p_{\theta', H}(h) \sum_{k<H} \gamma^k r(s_k, a_k)$ has at $\theta$ the gradient

$$\nabla J(\theta) = \sum_h p_{\theta, H}(h)\, G_0(h) \sum_{t=0}^{H-1} \psi(s_t, a_t), \qquad
G_0(h) = \sum_{k=0}^{H-1} \gamma^k r(s_k, a_k).$$

Source: derived here. Background: R. J. Williams, *Simple statistical gradient-following algorithms
for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not read;
unverified). -/
theorem hasGradientAt_truncatedDiscountedValue
    (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s₀ : S) (γ : ℝ) (H : ℕ) :
    HasGradientAt
      (fun θ' => HistoryPolicy.truncatedDiscountedValue M hM (π θ').toHistoryPolicy s₀ γ H)
      (∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ H h).toReal •
        reinforceEstimate M γ π θ H h) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold HistoryPolicy.truncatedDiscountedValue
  refine (HasFDerivAt.fun_sum (u := univ) fun h _ =>
    (hasFDerivAt_law_toReal M π hM hd s₀ H h).mul_const
      (History.discountedReturn M γ H h)).congr_fderiv ?_
  simp only [reinforceEstimate, map_sum, map_smulₛₗ, starRingEnd_apply, star_trivial, smul_smul]
  exact sum_congr rfl fun h _ => by rw [mul_comm]

/-! ### The score has mean zero given the past -/

/-- **The score has mean zero given the past.** Let $M$ be a Markov decision process with finitely
many states $S$ and actions $A$, rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$
that are nonnegative and sum to $1$ over $s'$, let $E$ be a real Hilbert space,
$\theta \mapsto \pi_\theta$ a family of stationary stochastic policies indexed by $E$ and $s_0$ a
state, and let $\theta \in E$ be such that, for all $s$ and $a$,
$\theta' \mapsto \pi_{\theta'}(a \mid s)$ is differentiable at $\theta$. Write
$\psi(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$, with the natural logarithm, and
$p_{\theta, n}$ for the law of the histories $h = (s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$
transitions from $s_0$, which gives $h$ the mass
$\prod_{t<n} \pi_\theta(a_t \mid s_t)\, P(s_{t+1} \mid s_t, a_t)$. Then for every integer $n \ge 0$
and all functions $F$ and $g$ of the histories of $n$ transitions, with values in $E$ and
$\mathbb{R}$,

$$\sum_{(h, a_n, s_{n+1})} p_{\theta, n+1}(h, a_n, s_{n+1})
\bigl(F(h) + g(h)\, \psi(s_n, a_n)\bigr) = \sum_h p_{\theta, n}(h)\, F(h),$$

where $s_n$ is the last state of $h$.

Source: derived here. Background: R. J. Williams, *Simple statistical gradient-following algorithms
for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not read;
unverified). -/
theorem sum_law_succ_smul_score (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s₀ : S) (n : ℕ) (F : History S A n → E)
    (g : History S A n → ℝ) :
    ∑ p : History S A (n + 1), (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ (n + 1) p).toReal •
        (F p.1 + g p.1 • score π θ (History.last n p.1) p.2.1) =
      ∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal • F h := by
  change ∑ p : History S A n × (A × S), _ = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [HistoryPolicy.law_toReal_apply_succ M hM (π θ).toHistoryPolicy s₀ n h,
    StochasticPolicy.toHistoryPolicy_actionLaw_toReal]
  have hs : ∀ a, ∑ s, ((HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal *
      (π θ).prob (History.last n h) a * M.prob (History.last n h) a s) •
        (F h + g h • score π θ (History.last n h) a) =
      ((HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal *
        (π θ).prob (History.last n h) a) • (F h + g h • score π θ (History.last n h) a) := by
    intro a
    rw [← sum_smul, ← mul_sum, hM.2, mul_one]
  rw [sum_congr rfl fun a _ => hs a]
  set L := (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal
  have h0 : ∑ a, (L * (π θ).prob (History.last n h) a) • (g h • score π θ (History.last n h) a) =
      0 := by
    simp only [mul_smul, smul_comm ((π θ).prob _ _) (g h)]
    rw [← smul_sum, ← smul_sum, sum_prob_smul_score π hd, smul_zero, smul_zero]
  simp only [smul_add, sum_add_distrib]
  rw [← sum_smul, ← mul_sum, StochasticPolicy.sum_prob, mul_one, h0, add_zero]

/-! ### Rewards-to-go -/

/-- **Rewards-to-go with a baseline are unbiased.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$, rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let $E$ be a real Hilbert space,
$\theta \mapsto \pi_\theta$ a family of stationary stochastic policies indexed by $E$ and $s_0$ a
state, and let $\theta \in E$ be such that, for all $s$ and $a$,
$\theta' \mapsto \pi_{\theta'}(a \mid s)$ is differentiable at $\theta$. Write
$\psi(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$, with the natural logarithm, and
$p_{\theta, n}$ for the law of the histories $h = (s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$
transitions from $s_0$, which gives $h$ the mass
$\prod_{t<n} \pi_\theta(a_t \mid s_t)\, P(s_{t+1} \mid s_t, a_t)$. Then for a real number $\gamma$,
a baseline $b : \mathbb{N} \times S \to \mathbb{R}$ and an integer $n \ge 0$,

$$\sum_h p_{\theta, n}(h)\, G_0(h) \sum_{t=0}^{n-1} \psi(s_t, a_t)
= \sum_h p_{\theta, n}(h) \sum_{t=0}^{n-1} \bigl(G_t(h) - b(t, s_t)\bigr)\, \psi(s_t, a_t),$$

where $G_t(h) = \sum_{k=t}^{n-1} \gamma^k r(s_k, a_k)$.

Source: derived here. Background: R. J. Williams, *Simple statistical gradient-following algorithms
for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not read;
unverified). -/
theorem sum_law_smul_reinforceEstimate
    (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s₀ : S) (γ : ℝ) (b : ℕ → S → ℝ) (n : ℕ) :
    ∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal •
        reinforceEstimate M γ π θ n h =
      ∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ n h).toReal •
        rewardToGoEstimate M γ b π θ n h := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp only [← smul_sub]
  induction n with
  | zero => simp [reinforceEstimate, rewardToGoEstimate]
  | succ n ih =>
    rw [← ih, ← sum_law_succ_smul_score M π hM hd s₀ n _
      fun h => History.discountedReturn M γ n h + b n (History.last n h)]
    refine sum_congr rfl fun ⟨h, a, s⟩ _ => ?_
    congr 1
    dsimp only
    rw [reinforceEstimate, rewardToGoEstimate_succ, sum_snoc, reinforceEstimate,
      History.discountedReturn]
    simp only [add_smul, smul_add]
    abel

/-- **The reward-to-go estimate gives the policy gradient.** Let $M$ be a Markov decision process
with finitely many states $S$ and actions $A$, rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, let $E$ be a real Hilbert space,
$\theta \mapsto \pi_\theta$ a family of stationary stochastic policies indexed by $E$ and $s_0$ a
state, and let $\theta \in E$ be such that, for all $s$ and $a$,
$\theta' \mapsto \pi_{\theta'}(a \mid s)$ is differentiable at $\theta$. Write
$\psi(s, a) = \nabla_\theta \log \pi_\theta(a \mid s)$, with the natural logarithm, and
$p_{\theta, n}$ for the law of the histories $h = (s_0, a_0, s_1, \dots, a_{n-1}, s_n)$ of $n$
transitions from $s_0$, which gives $h$ the mass
$\prod_{t<n} \pi_\theta(a_t \mid s_t)\, P(s_{t+1} \mid s_t, a_t)$. For a real number $\gamma$, a
baseline $b : \mathbb{N} \times S \to \mathbb{R}$ and an integer $H \ge 0$, the $H$-step discounted
value $J(\theta') = \sum_h p_{\theta', H}(h) \sum_{k<H} \gamma^k r(s_k, a_k)$ has at $\theta$ the
gradient

$$\nabla J(\theta) = \sum_h p_{\theta, H}(h) \sum_{t=0}^{H-1} \bigl(G_t(h) - b(t, s_t)\bigr)\,
\psi(s_t, a_t), \qquad G_t(h) = \sum_{k=t}^{H-1} \gamma^k r(s_k, a_k).$$

Source: derived here. Background: R. J. Williams, *Simple statistical gradient-following algorithms
for connectionist reinforcement learning*, Machine Learning 8 (1992), 229–256 (not read;
unverified). -/
theorem hasGradientAt_truncatedDiscountedValue_rewardToGo
    (hd : ∀ s a, DifferentiableAt ℝ (fun θ' => (π θ').prob s a) θ)
    (s₀ : S) (γ : ℝ) (b : ℕ → S → ℝ) (H : ℕ) :
    HasGradientAt
      (fun θ' => HistoryPolicy.truncatedDiscountedValue M hM (π θ').toHistoryPolicy s₀ γ H)
      (∑ h, (HistoryPolicy.law M hM (π θ).toHistoryPolicy s₀ H h).toReal •
        rewardToGoEstimate M γ b π θ H h) θ := by
  rw [← sum_law_smul_reinforceEstimate M π hM hd s₀ γ b H]
  exact hasGradientAt_truncatedDiscountedValue M π hM hd s₀ γ H

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.RewardToGo
