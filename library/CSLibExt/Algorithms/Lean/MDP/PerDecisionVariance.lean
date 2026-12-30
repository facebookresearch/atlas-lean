/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import MathlibExt.Probability.FiniteProbability

/-!
# Per-decision against trajectory importance sampling

To estimate the value of a target policy $\pi$ from one episode played by a behavior policy $b$, one
can weight the whole return by the product $\rho_H$ of the ratios $\pi / b$ of all $H$ actions (the
trajectory estimate), or weight the reward of each step $t$ only by the product $\rho_t$ of the
ratios of the actions up to that step (the per-decision estimate). When $b$ plays every action that
$\pi$ plays, term by term the second never has the larger variance. For the whole sum it can: the
late weight can make the errors of the rewards cancel, so that the trajectory estimate can have
variance $0$ where the per-decision estimate does not. The process is a finite Markov decision
process played for $H$ steps from a state $s_0$ by policies that may depend on the whole history;
the reward $r_t$ of step $t$ is any real function of the history of the first $t$ transitions.

* `returnUpTo`, `perDecisionEstimate`, `trajectoryEstimate`: the return $G_t = r_1 + \dots + r_t$;
  and, for weights $\rho$, the per-decision estimate $D_t = \sum_{u \le t} \rho_u r_u$ and the
  trajectory estimate $T_t = \rho_t G_t$. In the theorems $\rho_0 = 1$ and
  $\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$, where $h$ is made of $h'$, an action
  $a$ and a state.
* `mean_variance_perDecision`: when $b$ plays every action that $\pi$ plays, $T_H$ and $D_H$ have
  the mean of the return under $\pi$, and
  $\mathrm{Var}\, T_H - \mathrm{Var}\, D_H = E[(T_H - D_H)^2] + 2 \sum_{u \le H} c_u$, where
  $c_u = E[\rho_u r_u (\rho_u G_{u-1} - D_{u-1})]$.
* `variance_perDecision_le_of_single_reward`: when only one step has a nonzero reward,
  $\mathrm{Var}\, D_H \le \mathrm{Var}\, T_H$ if $b$ plays every action that $\pi$ plays, and
  $T_H = D_H$ when that step is the last.
* `perDecision_examples`: with one state, two actions, two steps, $\pi$ uniform and $b = (1/3, 2/3)$
  on the actions $x$ and $y$: for the rewards $1$ and then $1$ when the second action is $y$,
  $\mathrm{Var}\, D_2 = 27/64 > 9/32 = \mathrm{Var}\, T_2$; for the rewards $1$ and $-1$,
  $\mathrm{Var}\, T_2 = 0 < 9/64 = \mathrm{Var}\, D_2$; for the rewards $1$ and $0$,
  $\mathrm{Var}\, D_2 = 1/8 < 17/64 = \mathrm{Var}\, T_2$.

**Reading.** When $b$ plays every action that $\pi$ plays, the difference of the variances is the
mean square of the difference of the estimates plus cross terms in which the late weight $\rho_u$
multiplies the rewards collected before step $u$. With a single reward the cross terms vanish; with
rewards that cancel they can make the per-decision estimate the worse one, even for nonnegative
rewards. Nothing is stated about weighted (self-normalized) estimates.

## References

* D. Precup, R. S. Sutton and S. Singh, *Eligibility traces for off-policy policy evaluation*,
  Proceedings of the 17th International Conference on Machine Learning (2000).
* M. Rowland, A. Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney,
  *Conditional importance sampling for off-policy learning*, Proceedings of the 23rd International
  Conference on Artificial Intelligence and Statistics (2020).
* Y. Liu, P.-L. Bacon and E. Brunskill, *Understanding the curse of horizon in off-policy evaluation
  via conditional importance sampling*, Proceedings of the 37th International Conference on Machine
  Learning (2020).
-/

@[expose] public section

universe u

namespace Cslib.Algorithms.Lean.MarkovDecision.PerDecision

open Finset MathlibExt.Probability.FiniteProbability HistoryPolicy

variable {S A : Type u} {available : S → Set A}

/-- **Return of the first steps.** For rewards $r_1, r_2, \dots$, with $r_t$ a real function of the
history of the first $t$ transitions, and a history $h$ of $t$ transitions with first parts
$h_1, \dots, h_t$, the return is $G_t(h) = r_1(h_1) + \dots + r_t(h_t)$; $G_0 = 0$. In Lean the
family of rewards is indexed from $0$: its term $k$ is the reward of step $k + 1$.

Source: introduced here as notation. -/
def returnUpTo (r : (t : ℕ) → History S A (t + 1) → ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 0
  | t + 1, h => returnUpTo r t h.1 + r t h

/-- **Per-decision estimate.** For real weights $\rho_t$ on the histories of $t$ transitions and
rewards $r_1, r_2, \dots$, the per-decision estimate of a history $h$ of $t$ transitions with first
parts $h_1, \dots, h_t$ is $D_t(h) = \sum_{u \le t} \rho_u(h_u) r_u(h_u)$; $D_0 = 0$. In the
theorems the weights are the importance weights $\rho_0 = 1$ and
$\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$ of a target policy $\pi$ against a
behavior policy $b$, for a history $h$ made of $h'$, an action $a$ and a state.

Source: the per-decision importance-sampling estimate of D. Precup, R. S. Sutton and S. Singh,
*Eligibility traces for off-policy policy evaluation*, Proceedings of the 17th International
Conference on Machine Learning (2000), in substance; written here for history-dependent policies. -/
noncomputable def perDecisionEstimate (w : (t : ℕ) → History S A t → ℝ)
    (r : (t : ℕ) → History S A (t + 1) → ℝ) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 0
  | t + 1, h => perDecisionEstimate w r t h.1 + w (t + 1) h * r t h

/-- **Trajectory estimate.** For real weights $\rho_t$ on the histories of $t$ transitions and
rewards $r_1, r_2, \dots$ with returns $G$, the trajectory estimate of a history $h$ of $t$
transitions is $T_t(h) = \rho_t(h) G_t(h)$. In the theorems the weights are the importance weights
$\rho_0 = 1$ and $\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$ of a target policy $\pi$
against a behavior policy $b$, for a history $h$ made of $h'$, an action $a$ and a state.

Source: the trajectory-wise importance-sampling estimate of D. Precup, R. S. Sutton and S. Singh,
*Eligibility traces for off-policy policy evaluation*, Proceedings of the 17th International
Conference on Machine Learning (2000), in substance; written here for history-dependent policies. -/
noncomputable def trajectoryEstimate (w : (t : ℕ) → History S A t → ℝ)
    (r : (t : ℕ) → History S A (t + 1) → ℝ) (t : ℕ) (h : History S A t) : ℝ :=
  w t h * returnUpTo r t h

variable [Fintype S] [Fintype A] [DecidableEq S]

section Proofs

variable (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S)

private lemma sum_law (π : HistoryPolicy available) (t : ℕ) :
    ∑ h, (law M hM π s₀ t h).toReal = 1 :=
  sum_toReal_eq_one _

-- the mean of a function of the history of `t` transitions does not change one step later
private lemma sum_law_succ_fst (π : HistoryPolicy available) (t : ℕ) (F : History S A t → ℝ) :
    ∑ h : History S A (t + 1), (law M hM π s₀ (t + 1) h).toReal * F h.1 =
      ∑ h, (law M hM π s₀ t h).toReal * F h := by
  refine (sum_law_succ_mul M hM π s₀ t (fun x _ _ => F x)).trans ?_
  refine sum_congr rfl fun x _ => ?_
  simp only [← sum_mul, hM.2, one_mul, sum_toReal_eq_one]

variable {π b : HistoryPolicy available}
  (hcov : ∀ t h a, π.actionLaw t h a ≠ 0 → b.actionLaw t h a ≠ 0)
include hcov

omit [Fintype S] [Fintype A] [DecidableEq S] in
private lemma mul_ratio (t : ℕ) (h : History S A t) (a : A) :
    (b.actionLaw t h a).toReal * ((π.actionLaw t h a).toReal / (b.actionLaw t h a).toReal) =
      (π.actionLaw t h a).toReal := by
  by_cases hb : b.actionLaw t h a = 0
  · have hπ : π.actionLaw t h a = 0 := by
      by_contra hπ
      exact hcov t h a hπ hb
    simp [hb, hπ]
  · have : (b.actionLaw t h a).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hb, PMF.apply_ne_top _ _⟩
    field_simp

variable {w : (t : ℕ) → History S A t → ℝ}
  (hw : ∀ t (h : History S A (t + 1)), w (t + 1) h =
    w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal))
include hw

-- the behavior law times the weight is the target law
private lemma law_mul_weight (hw0 : ∀ h, w 0 h = 1) (t : ℕ) (h : History S A t) :
    (law M hM b s₀ t h).toReal * w t h = (law M hM π s₀ t h).toReal := by
  induction t with
  | zero =>
    rw [law_toReal_apply, law_toReal_apply, hw0]
    simp [weight, factors]
  | succ t ih =>
    obtain ⟨x, a, s⟩ := h
    rw [law_toReal_apply_succ, law_toReal_apply_succ, hw t (x, a, s)]
    dsimp only
    calc (law M hM b s₀ t x).toReal * (b.actionLaw t x a).toReal * M.prob (History.last t x) a s *
          (w t x * ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal))
        = ((law M hM b s₀ t x).toReal * w t x) * ((b.actionLaw t x a).toReal *
            ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal)) *
            M.prob (History.last t x) a s := by ring
      _ = _ := by rw [ih, mul_ratio hcov t x a]

-- the weight has mean one given the past
private lemma sum_law_succ_weight (t : ℕ) (F : History S A t → ℝ) :
    ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
        (w (t + 1) h * F h.1) =
      ∑ h, (law M hM b s₀ t h).toReal * (w t h * F h) := by
  refine (sum_law_succ_mul M hM b s₀ t (fun x a s => w (t + 1) (x, a, s) * F x)).trans
    ?_
  refine sum_congr rfl fun x _ => ?_
  simp only [hw, ← sum_mul, hM.2, one_mul]
  have : ∑ a, (b.actionLaw t x a).toReal * (w t x *
      ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal) * F x) =
      w t x * F x := by
    have e : ∀ a, (b.actionLaw t x a).toReal * (w t x *
        ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal) * F x) =
        (π.actionLaw t x a).toReal * (w t x * F x) := fun a => by
      calc (b.actionLaw t x a).toReal * (w t x *
            ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal) * F x)
          = ((b.actionLaw t x a).toReal *
            ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal)) *
            (w t x * F x) := by ring
        _ = _ := by rw [mul_ratio hcov t x a]
    simp only [e, ← sum_mul, sum_toReal_eq_one, one_mul]
  rw [this]

end Proofs

/-- **When $b$ plays every action that $\pi$ plays, the trajectory and per-decision estimates both
have the mean of the return under $\pi$, and the difference of their variances is
$E_b[(T_H - D_H)^2]$ plus twice the cross terms $E_b[\rho_u r_u (\rho_u G_{u-1} - D_{u-1})]$.**
Given the history up to a step, the later ratios have mean $1$ under $b$, so a weight can be
replaced by the weight up to that step without changing a mean; what is left of the difference of
the second moments is the mean square of the difference of the estimates and the terms in which the
late weight $\rho_u$ multiplies the rewards collected before step $u$. Let a Markov decision process
have finitely many states and actions and transition probabilities $P(s' \mid s, a) \ge 0$ that sum
to $1$ over $s'$, let $\pi$ (the target) and $b$ (the behavior) be history-dependent policies with
$b(a \mid h) > 0$ whenever $\pi(a \mid h) > 0$, let $s_0$ be a start state and $H$ a horizon, and
let $r_1, r_2, \dots$ be real rewards, $r_t$ a function of the history of the first $t$ transitions.
Let the weights be $\rho_0 = 1$ and $\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$ for a
history $h$ of $t + 1$ transitions made of the history $h'$ of its first $t$ transitions, an action
$a$ and a state, with $x / 0 = 0$. Let $E_b$ and $\mathrm{Var}_b$ be the mean and the variance under
the law of the history of $H$ transitions when $b$ plays from $s_0$, and $E_\pi$ the mean when $\pi$
plays. In Lean the family of rewards is indexed from $0$: its term $k$ is the reward of step
$k + 1$. Then:

1. $E_b[T_H] = E_\pi[G_H]$;
2. $E_b[D_H] = E_\pi[G_H]$;
3. $\mathrm{Var}_b\, T_H - \mathrm{Var}_b\, D_H = E_b[(T_H - D_H)^2] + 2 \sum_{u=1}^{H} c_u$, where
   $c_u = E_b[\rho_u r_u (\rho_u G_{u-1} - D_{u-1})]$ is a mean over the history of $u$ transitions,
   with $G_{u-1}$ and $D_{u-1}$ taken at its first $u - 1$ transitions.

Source: in substance, the means of both estimates are in D. Precup, R. S. Sutton and S. Singh,
*Eligibility traces for off-policy policy evaluation*, Proceedings of the 17th International
Conference on Machine Learning (2000), and that the per-decision estimate need not have the smaller
variance is in Y. Liu, P.-L. Bacon and E. Brunskill, *Understanding the curse of horizon in
off-policy evaluation via conditional importance sampling*, Proceedings of the 37th International
Conference on Machine Learning (2020). Derived here: the exact identity of item 3 for
history-dependent policies, and the proofs. -/
theorem mean_variance_perDecision (M : MDP S A ℝ) (hM : M.Stochastic)
    (π b : HistoryPolicy available)
    (hcov : ∀ t h a, π.actionLaw t h a ≠ 0 → b.actionLaw t h a ≠ 0) (s₀ : S)
    (w : (t : ℕ) → History S A t → ℝ) (hw0 : ∀ h, w 0 h = 1)
    (hw : ∀ t (h : History S A (t + 1)), w (t + 1) h =
      w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal))
    (r : (t : ℕ) → History S A (t + 1) → ℝ) (H : ℕ) :
    expectation (fun h => (law M hM b s₀ H h).toReal) (trajectoryEstimate w r H) =
      expectation (fun h => (law M hM π s₀ H h).toReal) (returnUpTo r H) ∧
    expectation (fun h => (law M hM b s₀ H h).toReal) (perDecisionEstimate w r H) =
      expectation (fun h => (law M hM π s₀ H h).toReal) (returnUpTo r H) ∧
    variance (fun h => (law M hM b s₀ H h).toReal) (trajectoryEstimate w r H) -
        variance (fun h => (law M hM b s₀ H h).toReal) (perDecisionEstimate w r H) =
      expectation (fun h => (law M hM b s₀ H h).toReal)
          (fun h => (trajectoryEstimate w r H h - perDecisionEstimate w r H h) ^ 2) +
        2 * ∑ u ∈ range H, expectation (fun h => (law M hM b s₀ (u + 1) h).toReal)
          (fun h => w (u + 1) h * r u h *
            (w (u + 1) h * returnUpTo r u h.1 - perDecisionEstimate w r u h.1)) := by
  -- the mean of the per-decision estimate, step by step
  have hD : ∀ t, ∑ h, (law M hM b s₀ t h).toReal * perDecisionEstimate w r t h =
      ∑ h, (law M hM π s₀ t h).toReal * returnUpTo r t h := by
    intro t
    induction t with
    | zero => simp [perDecisionEstimate, returnUpTo]
    | succ t ih =>
      simp only [perDecisionEstimate, returnUpTo, mul_add, sum_add_distrib]
      rw [sum_law_succ_fst M hM s₀ b t, sum_law_succ_fst M hM s₀ π t, ih]
      congr 1
      refine sum_congr rfl fun h _ => ?_
      rw [← law_mul_weight M hM s₀ hcov hw hw0 (t + 1) h]
      ring
  -- the cross term, step by step
  have hX : ∀ t, ∑ h, (law M hM b s₀ t h).toReal *
        (perDecisionEstimate w r t h * trajectoryEstimate w r t h) -
      ∑ h, (law M hM b s₀ t h).toReal * perDecisionEstimate w r t h ^ 2 =
      ∑ u ∈ range t, ∑ h, (law M hM b s₀ (u + 1) h).toReal *
        (w (u + 1) h * r u h *
          (w (u + 1) h * returnUpTo r u h.1 - perDecisionEstimate w r u h.1)) := by
    intro t
    induction t with
    | zero => simp [perDecisionEstimate]
    | succ t ih =>
      rw [sum_range_succ, ← ih]
      have h1 : ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
          (perDecisionEstimate w r (t + 1) h * trajectoryEstimate w r (t + 1) h) =
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            (w (t + 1) h *
              (perDecisionEstimate w r t h.1 * returnUpTo r t h.1)) +
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            (perDecisionEstimate w r t h.1 * (w (t + 1) h * r t h) +
              w (t + 1) h ^ 2 * r t h * returnUpTo r t h.1 +
              w (t + 1) h ^ 2 * r t h ^ 2) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        simp only [perDecisionEstimate, trajectoryEstimate, returnUpTo]
        ring
      have h2 : ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
          perDecisionEstimate w r (t + 1) h ^ 2 =
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            perDecisionEstimate w r t h.1 ^ 2 +
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            (2 * (perDecisionEstimate w r t h.1 * (w (t + 1) h * r t h)) +
              w (t + 1) h ^ 2 * r t h ^ 2) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        simp only [perDecisionEstimate]
        ring
      rw [h1, h2, sum_law_succ_weight M hM s₀ hcov hw t
          (fun x => perDecisionEstimate w r t x * returnUpTo r t x),
        sum_law_succ_fst M hM s₀ b t (fun x => perDecisionEstimate w r t x ^ 2)]
      have h3 : ∑ h, (law M hM b s₀ t h).toReal * (w t h *
          (perDecisionEstimate w r t h * returnUpTo r t h)) =
          ∑ h, (law M hM b s₀ t h).toReal *
            (perDecisionEstimate w r t h * trajectoryEstimate w r t h) :=
        sum_congr rfl fun h _ => by simp only [trajectoryEstimate]; ring
      rw [h3]
      have h4 : ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
          (perDecisionEstimate w r t h.1 * (w (t + 1) h * r t h) +
            w (t + 1) h ^ 2 * r t h * returnUpTo r t h.1 +
            w (t + 1) h ^ 2 * r t h ^ 2) -
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            (2 * (perDecisionEstimate w r t h.1 * (w (t + 1) h * r t h)) +
              w (t + 1) h ^ 2 * r t h ^ 2) =
          ∑ h : History S A (t + 1), (law M hM b s₀ (t + 1) h).toReal *
            (w (t + 1) h * r t h *
              (w (t + 1) h * returnUpTo r t h.1 -
                perDecisionEstimate w r t h.1)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun h _ => by ring
      linarith
  have hT : expectation (fun h => (law M hM b s₀ H h).toReal) (trajectoryEstimate w r H) =
      expectation (fun h => (law M hM π s₀ H h).toReal) (returnUpTo r H) := by
    simp only [expectation, trajectoryEstimate]
    exact sum_congr rfl fun h _ => by rw [← law_mul_weight M hM s₀ hcov hw hw0 H h]; ring
  have hD' : expectation (fun h => (law M hM b s₀ H h).toReal) (perDecisionEstimate w r H) =
      expectation (fun h => (law M hM π s₀ H h).toReal) (returnUpTo r H) := hD H
  refine ⟨hT, hD', ?_⟩
  rw [variance_eq_sub (sum_law M hM s₀ b H), variance_eq_sub (sum_law M hM s₀ b H), hT, hD']
  simp only [expectation]
  rw [← hX H]
  have e : ∀ h, (law M hM b s₀ H h).toReal * trajectoryEstimate w r H h ^ 2 =
      (law M hM b s₀ H h).toReal *
        (trajectoryEstimate w r H h - perDecisionEstimate w r H h) ^ 2 +
      2 * ((law M hM b s₀ H h).toReal *
        (perDecisionEstimate w r H h * trajectoryEstimate w r H h)) -
      2 * ((law M hM b s₀ H h).toReal * perDecisionEstimate w r H h ^ 2) +
      (law M hM b s₀ H h).toReal * perDecisionEstimate w r H h ^ 2 := fun h => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring


/-- **When only one step has a nonzero reward, the per-decision estimate has variance at most that
of the trajectory estimate if $b$ plays every action that $\pi$ plays, and the two estimates are
equal when that step is the last.** Before the step of the reward the return and the per-decision
estimate are zero, and after it the reward is zero, so every cross term of the difference of the
variances vanishes and what is left is a mean of squares. Let a Markov decision process have
finitely many states and actions and transition probabilities $P(s' \mid s, a) \ge 0$ that sum to
$1$ over $s'$, let $\pi$ (the target) and $b$ (the behavior) be history-dependent policies, let
$s_0$ be a start state and $H$ a horizon, and let $r_1, r_2, \dots$ be real rewards, $r_t$ a
function of the history of the first $t$ transitions. Let the weights be $\rho_0 = 1$ and
$\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$ for a history $h$ of $t + 1$ transitions
made of the history $h'$ of its first $t$ transitions, an action $a$ and a state, with $x / 0 = 0$.
Let $\mathrm{Var}_b$ be the variance under the law of the history of $H$ transitions when $b$ plays
from $s_0$. In Lean the family of rewards is indexed from $0$: its term $k$ is the reward of step
$k + 1$. Assume $r_t = 0$ for every step $t \ne t_0$. Then:

1. if $b(a \mid h) > 0$ whenever $\pi(a \mid h) > 0$, then
   $\mathrm{Var}_b\, D_H \le \mathrm{Var}_b\, T_H$;
2. if $H = t_0$, then $T_H = D_H$ at every history.

Source: in substance, the inequality for one reward is Proposition 3.2 of M. Rowland, A.
Harutyunyan, H. van Hasselt, D. Borsa, T. Schaul, R. Munos and W. Dabney, *Conditional importance
sampling for off-policy learning*, Proceedings of the 23rd International Conference on Artificial
Intelligence and Statistics (2020). Derived here: this form for history-dependent policies in
decision processes, as a case of the difference of the variances, and the proof. -/
theorem variance_perDecision_le_of_single_reward (M : MDP S A ℝ) (hM : M.Stochastic)
    (π b : HistoryPolicy available) (s₀ : S)
    (w : (t : ℕ) → History S A t → ℝ) (hw0 : ∀ h, w 0 h = 1)
    (hw : ∀ t (h : History S A (t + 1)), w (t + 1) h =
      w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal))
    (r : (t : ℕ) → History S A (t + 1) → ℝ) (u₀ : ℕ) (hr : ∀ t h, t ≠ u₀ → r t h = 0)
    (H : ℕ) :
    ((∀ t h a, π.actionLaw t h a ≠ 0 → b.actionLaw t h a ≠ 0) →
      variance (fun h => (law M hM b s₀ H h).toReal) (perDecisionEstimate w r H) ≤
        variance (fun h => (law M hM b s₀ H h).toReal) (trajectoryEstimate w r H)) ∧
    (H = u₀ + 1 → trajectoryEstimate w r H = perDecisionEstimate w r H) := by
  -- before the reward time, the return and the estimate are zero
  have hzero : ∀ t, t ≤ u₀ → ∀ h, returnUpTo r t h = 0 ∧ perDecisionEstimate w r t h = 0 := by
    intro t
    induction t with
    | zero => intro _ h; simp [returnUpTo, perDecisionEstimate]
    | succ t ih =>
      intro ht h
      have h0 := ih (by omega) h.1
      simp only [returnUpTo, perDecisionEstimate, h0.1, h0.2, hr t h (by omega)]
      simp
  refine ⟨fun hcov => ?_, ?_⟩
  · have hid := (mean_variance_perDecision M hM π b hcov s₀ w hw0 hw r H).2.2
    have hcross : ∑ u ∈ range H, expectation (fun h => (law M hM b s₀ (u + 1) h).toReal)
        (fun h => w (u + 1) h * r u h *
          (w (u + 1) h * returnUpTo r u h.1 - perDecisionEstimate w r u h.1)) =
        0 := by
      refine sum_eq_zero fun u _ => ?_
      simp only [expectation]
      refine sum_eq_zero fun h _ => ?_
      by_cases hu : u = u₀
      · subst hu
        rw [(hzero u le_rfl h.1).1, (hzero u le_rfl h.1).2]
        ring
      · rw [hr u h hu]
        ring
    have hsq : 0 ≤ expectation (fun h => (law M hM b s₀ H h).toReal)
        (fun h => (trajectoryEstimate w r H h - perDecisionEstimate w r H h) ^ 2) := by
      simp only [expectation]
      exact sum_nonneg fun h _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    rw [hcross, mul_zero, add_zero] at hid
    linarith
  · rintro rfl
    funext h
    have h0 := hzero u₀ le_rfl h.1
    simp only [trajectoryEstimate, returnUpTo, perDecisionEstimate, h0.1, h0.2]
    ring


/-- **With one state, two actions, two steps, $\pi$ uniform and $b = (1/3, 2/3)$ on the actions $x$
and $y$: for the rewards $1$ and then $1$ when the second action is $y$, the per-decision estimate
has variance $27/64$ and the trajectory estimate $9/32$; for the rewards $1$ and $-1$, $9/64$ and
$0$; for the rewards $1$ and $0$, $1/8$ and $17/64$.** The late weight can make the errors of the
rewards cancel: with the rewards $1$ and $-1$ the return is $0$, so the trajectory estimate has
variance $0$, while the per-decision estimate weights the two rewards by different weights. With the
rewards $1$ and then $1$ when the second action is $y$, the second reward is paid where the late
ratio $\pi / b = 3/4$ is below $1$, and the late ratio times the return is $3/2$ for both second
actions. There is a Markov decision process with one state and the two actions $x$ and $y$ (false
and true in Lean), policies $\pi$ with $\pi(a \mid h) = 1/2$ and $b$ with $b(x \mid h) = 1/3$ and
$b(y \mid h) = 2/3$ at every history $h$, and the weights $\rho_0 = 1$ and
$\rho_{t+1}(h) = \rho_t(h') \pi(a \mid h') / b(a \mid h')$, such that, with the variances under the
law of the history of two transitions when $b$ plays:

1. for $r_1 = 1$ and $r_2 = 1$ if the second action is $y$ and $0$ otherwise, the per-decision
   estimate has variance $27/64$ and the trajectory estimate $9/32$;
2. for $r_1 = 1$ and $r_2 = -1$, the per-decision estimate has variance $9/64$ and the trajectory
   estimate $0$;
3. for $r_1 = 1$ and $r_2 = 0$, the per-decision estimate has variance $1/8$ and the trajectory
   estimate $17/64$.

Source: in substance, that the per-decision estimate need not have the smaller variance is in Y.
Liu, P.-L. Bacon and E. Brunskill, *Understanding the curse of horizon in off-policy evaluation via
conditional importance sampling*, Proceedings of the 37th International Conference on Machine
Learning (2020). Derived here: these examples and the proof. -/
theorem perDecision_examples :
    let M : MDP Unit Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩
    let r₁ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t h =>
      if t = 0 then 1 else if h.2.1 then 1 else 0
    let r₂ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t _ => if t = 0 then 1 else -1
    let r₃ : (t : ℕ) → History Unit Bool (t + 1) → ℝ := fun t _ => if t = 0 then 1 else 0
    ∃ (hM : M.Stochastic) (π b : HistoryPolicy fun _ : Unit => (Set.univ : Set Bool))
      (w : (t : ℕ) → History Unit Bool t → ℝ),
      (∀ t h a, (π.actionLaw t h a).toReal = 1 / 2) ∧
      (∀ t h, (b.actionLaw t h false).toReal = 1 / 3 ∧ (b.actionLaw t h true).toReal = 2 / 3) ∧
      (∀ h, w 0 h = 1) ∧
      (∀ t (h : History Unit Bool (t + 1)), w (t + 1) h =
        w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal)) ∧
      variance (fun h => (law M hM b () 2 h).toReal) (perDecisionEstimate w r₁ 2) = 27 / 64 ∧
      variance (fun h => (law M hM b () 2 h).toReal) (trajectoryEstimate w r₁ 2) = 9 / 32 ∧
      variance (fun h => (law M hM b () 2 h).toReal) (perDecisionEstimate w r₂ 2) = 9 / 64 ∧
      variance (fun h => (law M hM b () 2 h).toReal) (trajectoryEstimate w r₂ 2) = 0 ∧
      variance (fun h => (law M hM b () 2 h).toReal) (perDecisionEstimate w r₃ 2) = 1 / 8 ∧
      variance (fun h => (law M hM b () 2 h).toReal) (trajectoryEstimate w r₃ 2) = 17 / 64 := by
  intro M r₁ r₂ r₃
  have hM : M.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M]⟩
  let π : HistoryPolicy fun _ : Unit => (Set.univ : Set Bool) :=
    ⟨fun _ _ => PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
      rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num), fun _ _ _ ha => (ha (Set.mem_univ _)).elim⟩
  let b : HistoryPolicy fun _ : Unit => (Set.univ : Set Bool) :=
    ⟨fun _ _ => PMF.ofFintype (fun a => ENNReal.ofReal (if a then 2 / 3 else 1 / 3)) (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num), fun _ _ _ ha => (ha (Set.mem_univ _)).elim⟩
  have hπ : ∀ t h a, (π.actionLaw t h a).toReal = 1 / 2 := fun t h a => by
    simp only [π, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hb : ∀ t h, (b.actionLaw t h false).toReal = 1 / 3 ∧ (b.actionLaw t h true).toReal = 2 / 3 :=
    fun t h => by
      simp only [b, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
      exact ⟨ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)⟩
  -- the mean of a function of the history of two transitions under the behavior policy
  have hE : ∀ F : History Unit Bool 2 → ℝ,
      expectation (fun h => (law M hM b () 2 h).toReal) F =
        ∑ a₀, ∑ a₁, (b.actionLaw 0 () a₀).toReal * (b.actionLaw 1 ((), a₀, ()) a₁).toReal *
          F (((), a₀, ()), a₁, ()) := by
    intro F
    simp only [expectation]
    refine (sum_law_succ_mul M hM b () 1 (fun x a s => F (x, a, s))).trans ?_
    refine (sum_law_succ_mul M hM b () 0 (fun x a s => ∑ a', (b.actionLaw 1 (x, a, s) a').toReal *
      ∑ s', M.prob (History.last 1 (x, a, s)) a' s' * F ((x, a, s), a', s'))).trans ?_
    have h0 : (law M hM b () 0 ()).toReal = 1 := by
      rw [law_toReal_apply]
      simp [weight, factors, History.origin]
    simp only [Fintype.sum_unique, M, one_mul, mul_sum]
    rw [show (default : History Unit Bool 0) = () from rfl, h0]
    simp only [one_mul]
    refine sum_congr rfl fun a₀ _ => sum_congr rfl fun a₁ _ => ?_
    ring
  have hvar : ∀ F : History Unit Bool 2 → ℝ,
      variance (fun h => (law M hM b () 2 h).toReal) F =
        expectation (fun h => (law M hM b () 2 h).toReal) (fun h => F h ^ 2) -
          expectation (fun h => (law M hM b () 2 h).toReal) F ^ 2 :=
    fun F => variance_eq_sub (sum_law M hM () b 2) F
  let w : (t : ℕ) → History Unit Bool t → ℝ := fun t =>
    Nat.rec (motive := fun t => History Unit Bool t → ℝ) (fun _ => 1)
      (fun t f h => f h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal))
      t
  have hw0 : ∀ h, w 0 h = 1 := fun _ => rfl
  have hw : ∀ t (h : History Unit Bool (t + 1)), w (t + 1) h =
      w t h.1 * ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal) :=
    fun _ _ => rfl
  have hbf : ∀ t h, (b.actionLaw t h false).toReal = 1 / 3 := fun t h => (hb t h).1
  have hbt : ∀ t h, (b.actionLaw t h true).toReal = 2 / 3 := fun t h => (hb t h).2
  refine ⟨hM, π, b, w, hπ, hb, hw0, hw, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hvar, hE, hE]
    norm_num [hbf, hbt, hπ, perDecisionEstimate, trajectoryEstimate, returnUpTo, hw, hw0, r₁, r₂,
      r₃]


end Cslib.Algorithms.Lean.MarkovDecision.PerDecision
