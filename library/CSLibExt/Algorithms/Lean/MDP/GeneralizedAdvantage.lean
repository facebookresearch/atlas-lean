/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyTrajectory
public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The exact bias of generalized advantage estimation

Policy-gradient methods estimate the advantage $A^\pi(s, a) = Q^\pi(s, a) - V^\pi(s)$ of an action
from one trajectory and an approximate value function $V$. With the temporal differences
$\delta_l = r_l + \gamma V(x_{l+1}) - V(x_l)$ along the trajectory $(x_0, a_0, x_1, a_1, \dots)$,
the generalized advantage estimate is $\hat A = \sum_{l \ge 0} (\gamma\lambda)^l \delta_l$ for
$0 \le \lambda \le 1$. This file computes its mean exactly, for any $V$.

## Results

* `tsum_tdError_eq`: along any bounded sequence of rewards and values, the estimate is the
  average $(1 - \lambda) \sum_{k \ge 1} \lambda^{k-1} \hat A^{(k)}$ of the $k$-step estimates
  $\hat A^{(k)} = \sum_{l < k} \gamma^l r_l + \gamma^k V(x_k) - V(x_0)$ when $\lambda < 1$, and the
  discounted return minus $V(x_0)$ when $\lambda = 1$.
* `integral_gae_eq`: in a finite MDP, under the law of the trajectory that starts at the state $s$
  with the action $a$ and then follows a stochastic policy $\pi$, the estimate is integrable and,
  with $e = V^\pi - V$, $E[\hat A] = A^\pi(s, a) + e(s) - (1 - \lambda)\gamma
  \sum_{l \ge 0} (\gamma\lambda)^l E[e(x_{l+1})]$.
  Hence for $\lambda = 1$, or for $V = V^\pi$, the mean differs from $A^\pi(s, \cdot)$ by a
  quantity that does not depend on the action. In general the mean differs from
  $A^\pi(s, a) + e(s)$ by at most $\gamma(1 - \lambda)/(1 - \gamma\lambda)$ times the largest
  error of $V$, and the bound is attained when the error is constant.

The part $e(s)$ of the bias disappears in a policy gradient: the gradients of the probabilities
$\pi(\cdot \mid s)$ sum to $0$ over the actions, and the second theorem holds for any weights $g(a)$
of sum $0$.

## Implementation notes

The law of the trajectory is the law of the infinite trajectory of a history-dependent policy,
`HistoryPolicy.trajectoryMeasure`, for the policy `firstThen π a` that plays `a` at time `0` and
then `π`; it is `pairLaw M hM π s a`. The temporal difference `tdError M γ V ω l` and the estimate
`gae M γ lam V ω` are functions of the trajectory `ω : ℕ → S × A`, whose point `ω l` is
$(x_l, a_l)$; the rewards are those of the MDP, `M.reward`. The value $V^\pi$ and the advantage
$A^\pi$ are `Simplex.stochValue` and `Simplex.advantage`.

Proof ideas. Each temporal difference is a function of the first $l + 1$ transitions, so its mean
is a finite sum against the law of the histories. Since
$r + \gamma \sum_y P(y \mid x, b) V(y) = Q^\pi(x, b) - \gamma \sum_y P(y \mid x, b) e(y)$,
$E[\delta_0] = A^\pi(s, a) + e(s) - \gamma E[e(x_1)]$, and for $l \ge 1$, where the action is drawn
from $\pi$, the Bellman equation gives $E[\delta_l] = E[e(x_l)] - \gamma E[e(x_{l+1})]$. The
estimate is bounded, so its mean is the sum of these means with the weights $(\gamma\lambda)^l$,
and the sum rearranges into the formula. The pathwise identities telescope: the partial sums of
$\gamma^l \delta_l$ are the $k$-step estimates.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.GeneralizedAdvantage

open Finset MeasureTheory
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy stochValue)

universe u

/-! ### The pathwise identities -/

-- A bounded sequence times a geometric sequence is summable.
private lemma summable_geom_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ l, |f l| ≤ C) : Summable fun l => q ^ l * f l :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_right C) fun l => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 l)]
    exact mul_le_mul_of_nonneg_left (hf l) (pow_nonneg hq0 l)

-- The partial sums of the discounted temporal differences telescope.
private lemma sum_range_td (γ : ℝ) (r v : ℕ → ℝ) (k : ℕ) :
    ∑ l ∈ range k, γ ^ l * (r l + γ * v (l + 1) - v l) =
      ∑ l ∈ range k, γ ^ l * r l + γ ^ k * v k - v 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, pow_succ]
    ring

/-- **Generalized advantage estimates as averages of multi-step estimates.** Let
$0 \le \gamma < 1$ and let $(r_l)_{l \ge 0}$ and $(v_l)_{l \ge 0}$ be real sequences bounded in
absolute value by a constant $C$, for instance the rewards along a trajectory and the values of an
approximate value function at its states. Write $\delta_l = r_l + \gamma v_{l+1} - v_l$ for the
temporal differences and, for $k \ge 1$,
$\hat A^{(k)} = \sum_{l < k} \gamma^l r_l + \gamma^k v_k - v_0$ for the $k$-step estimates. Then:

1. for $0 \le \lambda < 1$,
   $\sum_{l \ge 0} (\gamma\lambda)^l \delta_l
   = (1 - \lambda) \sum_{k \ge 1} \lambda^{k-1} \hat A^{(k)}$;
2. $\sum_{l \ge 0} \gamma^l \delta_l = \sum_{l \ge 0} \gamma^l r_l - v_0$, the discounted return
   minus $v_0$.

Source: items 1 and 2 are known: J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P. Abbeel,
*High-Dimensional Continuous Control Using Generalized Advantage Estimation*, ICLR 2016 (not read;
unverified). -/
theorem tsum_tdError_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r v : ℕ → ℝ) {C : ℝ}
    (hr : ∀ l, |r l| ≤ C) (hv : ∀ l, |v l| ≤ C) :
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      ∑' l, (γ * lam) ^ l * (r l + γ * v (l + 1) - v l) =
        (1 - lam) * ∑' k, lam ^ k *
          (∑ l ∈ range (k + 1), γ ^ l * r l + γ ^ (k + 1) * v (k + 1) - v 0)) ∧
    ∑' l, γ ^ l * (r l + γ * v (l + 1) - v l) = ∑' l, γ ^ l * r l - v 0 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hr 0)
  have hδ : ∀ l, |r l + γ * v (l + 1) - v l| ≤ 3 * C := fun l => by
    have h1 := hr l
    have h2 := hv (l + 1)
    have h3 := hv l
    have h4 : |γ * v (l + 1)| ≤ C := by
      rw [abs_mul, abs_of_nonneg hγ0]
      nlinarith [abs_nonneg (v (l + 1))]
    calc |r l + γ * v (l + 1) - v l| ≤ |r l + γ * v (l + 1)| + |v l| := abs_sub _ _
      _ ≤ |r l| + |γ * v (l + 1)| + |v l| := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * C := by linarith
  refine ⟨fun lam hl0 hl1 => ?_, ?_⟩
  · set a : ℕ → ℝ := fun l => γ ^ l * (r l + γ * v (l + 1) - v l) with ha
    set S : ℕ → ℝ := fun k => ∑ l ∈ range k, a l with hS
    have hgeom : ∀ k, ∑ l ∈ range k, γ ^ l ≤ (1 - γ)⁻¹ := fun k => by
      rw [← tsum_geometric_of_lt_one hγ0 hγ1]
      exact (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum _ fun l _ => pow_nonneg hγ0 l
    have ha3 : ∀ l, |a l| ≤ 3 * C := fun l => by
      rw [ha, abs_mul, abs_of_nonneg (pow_nonneg hγ0 l)]
      calc γ ^ l * |r l + γ * v (l + 1) - v l| ≤ 1 * (3 * C) :=
            mul_le_mul (pow_le_one₀ hγ0 hγ1.le) (hδ l) (abs_nonneg _) zero_le_one
        _ = 3 * C := one_mul _
    have hS3 : ∀ k, |S k| ≤ 3 * C * (1 - γ)⁻¹ := fun k => by
      calc |S k| ≤ ∑ l ∈ range k, |a l| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ range k, γ ^ l * (3 * C) := sum_le_sum fun l _ => by
            rw [ha, abs_mul, abs_of_nonneg (pow_nonneg hγ0 l)]
            exact mul_le_mul_of_nonneg_left (hδ l) (pow_nonneg hγ0 l)
        _ = (∑ l ∈ range k, γ ^ l) * (3 * C) := by rw [sum_mul]
        _ ≤ (1 - γ)⁻¹ * (3 * C) := mul_le_mul_of_nonneg_right (hgeom k) (by positivity)
        _ = 3 * C * (1 - γ)⁻¹ := by ring
    have hT := summable_geom_mul hl0 hl1 (f := fun k => S (k + 1)) fun k => hS3 (k + 1)
    have hSs := summable_geom_mul hl0 hl1 (f := S) hS3
    have has := summable_geom_mul hl0 hl1 (f := a) ha3
    have hrhs : ∀ k, ∑ l ∈ range (k + 1), γ ^ l * r l + γ ^ (k + 1) * v (k + 1) - v 0 =
        S (k + 1) := fun k => (sum_range_td γ r v (k + 1)).symm
    have hlhs : (fun l => (γ * lam) ^ l * (r l + γ * v (l + 1) - v l)) =
        fun l => lam ^ l * a l := funext fun l => by
      simp only [ha, mul_pow]
      ring
    simp only [hrhs, hlhs]
    set T := ∑' k, lam ^ k * S (k + 1) with hTdef
    have hsplit : T = ∑' k, lam ^ k * S k + ∑' k, lam ^ k * a k := by
      rw [hTdef, ← Summable.tsum_add hSs has]
      congr 1
      funext k
      simp only [hS, sum_range_succ]
      ring
    have hshift : ∑' k, lam ^ k * S k = lam * T := by
      rw [hSs.tsum_eq_zero_add, hTdef, ← tsum_mul_left]
      simp only [hS, range_zero, sum_empty, mul_zero, zero_add, pow_succ]
      congr 1
      funext k
      ring
    rw [hshift] at hsplit
    linarith
  · have hs1 := summable_geom_mul hγ0 hγ1 hr
    have hs2 := summable_geom_mul hγ0 hγ1 (f := fun l => v (l + 1)) fun l => hv (l + 1)
    have hs3 := summable_geom_mul hγ0 hγ1 hv
    have e : (fun l => γ ^ l * (r l + γ * v (l + 1) - v l)) =
        fun l => (γ ^ l * r l + γ * (γ ^ l * v (l + 1))) - γ ^ l * v l := funext fun l => by ring
    have h4 : ∑' l, γ ^ (l + 1) * v (l + 1) = γ * ∑' l, γ ^ l * v (l + 1) := by
      rw [← tsum_mul_left]
      congr 1
      funext l
      ring
    rw [e, Summable.tsum_sub (hs1.add (hs2.mul_left γ)) hs3,
      Summable.tsum_add hs1 (hs2.mul_left γ), tsum_mul_left, hs3.tsum_eq_zero_add, h4]
    simp

/-! ### The trajectory after a first action -/

variable {S A : Type u} [Fintype S] [Fintype A]

/-- **Policy that plays a fixed action first.** For a stationary stochastic policy $\pi$ on finite
sets of states and actions and an action $a$, the history-dependent policy that plays $a$ at time
$0$ and, at every time $t \ge 1$, draws the action from $\pi(\cdot \mid x_t)$, where $x_t$ is the
last state of the history.

Source: introduced here. -/
noncomputable def firstThen (π : StochasticPolicy S A) (a : A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t := match t with
    | 0 => fun _ => PMF.pure a
    | t + 1 => fun h => PMF.ofFintype (fun b => ENNReal.ofReal (π.prob (History.last (t + 1) h) b))
        (by rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => π.prob_nonneg _ b, π.sum_prob,
          ENNReal.ofReal_one])
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

omit [Fintype S] in
private lemma sum_firstThen_zero (π : StochasticPolicy S A) (a : A) (h : History S A 0)
    (f : A → ℝ) : ∑ b, ((firstThen π a).actionLaw 0 h b).toReal * f b = f a := by
  classical
  simp only [firstThen, PMF.pure_apply]
  rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype S] in
private lemma firstThen_succ (π : StochasticPolicy S A) (a : A) (t : ℕ) (h : History S A (t + 1))
    (b : A) : ((firstThen π a).actionLaw (t + 1) h b).toReal =
      π.prob (History.last (t + 1) h) b := by
  simp only [firstThen, PMF.ofFintype_apply, ENNReal.toReal_ofReal (π.prob_nonneg _ b)]

variable [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- **Law of the trajectory started with a state and an action.** For a Markov decision process with
finitely many states and actions and transition probabilities $P(y \mid x, b)$ that are nonnegative
and sum to $1$ over $y$, a stationary stochastic policy $\pi$, a state $s$ and an action $a$, the
law of the infinite trajectory $(x_0, a_0, x_1, a_1, \dots)$ with $x_0 = s$, $a_0 = a$, $x_{l+1}$
drawn from $P(\cdot \mid x_l, a_l)$ and, for $l \ge 1$, $a_l$ drawn from $\pi(\cdot \mid x_l)$.

Source: introduced here. -/
noncomputable def pairLaw (M : MDP S A ℝ) (hM : M.Stochastic) (π : StochasticPolicy S A) (s : S)
    (a : A) : Measure (ℕ → S × A) :=
  HistoryPolicy.trajectoryMeasure M hM (firstThen π a) s

/-- **The law of the trajectory with a given first action is a probability measure.** For a finite
Markov decision process with stochastic transitions, a stochastic policy $\pi$, a state $s$ and an
action $a$, the law of the sequence of states and actions that starts at $(s, a)$ and then follows
$\pi$ has total mass $1$.

Source: introduced here. -/
instance isProbabilityMeasure_pairLaw (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : StochasticPolicy S A) (s : S) (a : A) :
    IsProbabilityMeasure (pairLaw M hM π s a) := by
  unfold pairLaw
  infer_instance

/-- **Temporal difference along a trajectory.** For rewards $r(x, b)$, a real number $\gamma$, a
real function $V$ of the states, a trajectory $(x_0, a_0, x_1, a_1, \dots)$ and $l \ge 0$,
$\delta_l = r(x_l, a_l) + \gamma V(x_{l+1}) - V(x_l)$.

Source: introduced here as notation. -/
def tdError (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) (ω : ℕ → S × A) (l : ℕ) : ℝ :=
  M.reward (ω l).1 (ω l).2 + γ * V (ω (l + 1)).1 - V (ω l).1

/-- **Generalized advantage estimate.** For rewards $r(x, b)$, real numbers $\gamma$ and $\lambda$,
a real function $V$ of the states and a trajectory $(x_0, a_0, x_1, a_1, \dots)$, $\hat A = \sum_{l
\ge 0} (\gamma\lambda)^l \delta_l$ with $\delta_l = r(x_l, a_l) + \gamma V(x_{l+1}) - V(x_l)$, the
sum being read as $0$ when the series is not summable.

Source: the generalized advantage estimate of J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P.
Abbeel, *High-Dimensional Continuous Control Using Generalized Advantage Estimation*, ICLR 2016 (not
read; unverified). -/
noncomputable def gae (M : MDP S A ℝ) (γ lam : ℝ) (V : S → ℝ) (ω : ℕ → S × A) : ℝ :=
  ∑' l, (γ * lam) ^ l * tdError M γ V ω l

variable {M : MDP S A ℝ} (hM : M.Stochastic) (π : StochasticPolicy S A) (s : S) (a : A)

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
omit [Fintype S] [Fintype A] in
-- A function of the state, the action and the next state at time `l` is a function of the first
-- `l + 1` transitions.
private lemma step_eq_ofTrajectory (F : S → A → S → ℝ) (ω : ℕ → S × A) (l : ℕ) :
    F (ω l).1 (ω l).2 (ω (l + 1)).1 = (fun p : History S A (l + 1) =>
      F (History.last l p.1) p.2.1 p.2.2) (History.ofTrajectory ω (l + 1)) := by
  simp only [History.ofTrajectory, History.last_ofTrajectory]

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
omit [Fintype S] [Fintype A] in
private lemma state_eq_ofTrajectory (f : S → ℝ) (ω : ℕ → S × A) (l : ℕ) :
    f (ω l).1 = (fun h : History S A l => f (History.last l h)) (History.ofTrajectory ω l) := by
  simp only [History.last_ofTrajectory]

-- The mean of a function of the state, the action and the next state at time `l`.
private lemma integral_step (l : ℕ) (F : S → A → S → ℝ) :
    ∫ ω, F (ω l).1 (ω l).2 (ω (l + 1)).1 ∂pairLaw M hM π s a =
      ∑ h : History S A l, (HistoryPolicy.law M hM (firstThen π a) s l h).toReal *
        ∑ b, ((firstThen π a).actionLaw l h b).toReal *
          ∑ y, M.prob (History.last l h) b y * F (History.last l h) b y := by
  calc ∫ ω, F (ω l).1 (ω l).2 (ω (l + 1)).1 ∂pairLaw M hM π s a
      = ∫ ω, (fun p : History S A (l + 1) => F (History.last l p.1) p.2.1 p.2.2)
          (History.ofTrajectory ω (l + 1)) ∂pairLaw M hM π s a :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => step_eq_ofTrajectory F ω l)
    _ = ∑ p : History S A (l + 1), (HistoryPolicy.law M hM (firstThen π a) s (l + 1) p).toReal *
          F (History.last l p.1) p.2.1 p.2.2 :=
        HistoryPolicy.integral_comp_ofTrajectory M hM (firstThen π a) s (l + 1)
          (fun p : History S A (l + 1) => F (History.last l p.1) p.2.1 p.2.2)
    _ = _ := HistoryPolicy.sum_law_succ_mul M hM (firstThen π a) s l
        (fun h b y => F (History.last l h) b y)

-- The mean of a function of the state at time `l`.
private lemma integral_state (l : ℕ) (f : S → ℝ) :
    ∫ ω, f (ω l).1 ∂pairLaw M hM π s a =
      ∑ h : History S A l, (HistoryPolicy.law M hM (firstThen π a) s l h).toReal *
        f (History.last l h) := by
  calc ∫ ω, f (ω l).1 ∂pairLaw M hM π s a
      = ∫ ω, (fun h : History S A l => f (History.last l h)) (History.ofTrajectory ω l)
          ∂pairLaw M hM π s a :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => state_eq_ofTrajectory f ω l)
    _ = _ := HistoryPolicy.integral_comp_ofTrajectory M hM (firstThen π a) s l
        (fun h : History S A l => f (History.last l h))

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
private lemma sum_law_toReal (l : ℕ) :
    ∑ h : History S A l, (HistoryPolicy.law M hM (firstThen π a) s l h).toReal = 1 := by
  have h := (HistoryPolicy.law M hM (firstThen π a) s l).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun h _ => PMF.apply_ne_top _ h, h, ENNReal.toReal_one]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
private lemma law_zero_self : (HistoryPolicy.law M hM (firstThen π a) s 0 s).toReal = 1 := by
  rw [HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
private lemma law_zero_ne {x : S} (hx : x ≠ s) :
    (HistoryPolicy.law M hM (firstThen π a) s 0 x).toReal = 0 := by
  rw [HistoryPolicy.law_toReal_apply]
  simp [HistoryPolicy.weight, History.origin, hx]

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- A sum against the law of the histories with no transition is the value at `s`.
private lemma sum_law_zero (g : S → ℝ) :
    ∑ h : History S A 0, (HistoryPolicy.law M hM (firstThen π a) s 0 h).toReal * g h = g s := by
  change ∑ h : S, (HistoryPolicy.law M hM (firstThen π a) s 0 h).toReal * g h = g s
  rw [sum_eq_single s (fun x _ hx => by rw [law_zero_ne hM π s a hx, zero_mul]) (by simp),
    law_zero_self, one_mul]

omit [DecidableEq S] in
-- At time `0`, the mean of a function of the state, the action and the next state is its mean
-- over the next state from `(s, a)`.
private lemma integral_step_zero (F : S → A → S → ℝ) :
    ∫ ω, F (ω 0).1 (ω 0).2 (ω 1).1 ∂pairLaw M hM π s a = ∑ y, M.prob s a y * F s a y := by
  classical
  rw [integral_step hM π s a 0 F]
  simp only [sum_firstThen_zero]
  exact sum_law_zero hM π s a (fun x => ∑ y, M.prob x a y * F x a y)

omit [DecidableEq S] in
-- After time `0`, the action is drawn from `π`.
private lemma integral_step_succ (l : ℕ) (F : S → A → S → ℝ) :
    ∫ ω, F (ω (l + 1)).1 (ω (l + 1)).2 (ω (l + 2)).1 ∂pairLaw M hM π s a =
      ∫ ω, (∑ b, π.prob (ω (l + 1)).1 b * ∑ y, M.prob (ω (l + 1)).1 b y *
        F (ω (l + 1)).1 b y) ∂pairLaw M hM π s a := by
  classical
  rw [integral_step hM π s a (l + 1) F, integral_state hM π s a (l + 1)
    (fun x => ∑ b, π.prob x b * ∑ y, M.prob x b y * F x b y)]
  simp only [firstThen_succ]

omit [DecidableEq S] in
private lemma integral_state_zero (f : S → ℝ) : ∫ ω, f (ω 0).1 ∂pairLaw M hM π s a = f s := by
  classical
  rw [integral_state hM π s a 0 f]
  exact sum_law_zero hM π s a f

omit [DecidableEq S] in
-- The mean of a bounded function of the state at time `l` is bounded.
private lemma abs_integral_state_le (l : ℕ) {f : S → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |∫ ω, f (ω l).1 ∂pairLaw M hM π s a| ≤ B := by
  classical
  rw [integral_state hM π s a l f]
  calc |∑ h : History S A l, (HistoryPolicy.law M hM (firstThen π a) s l h).toReal *
        f (History.last l h)|
      ≤ ∑ h : History S A l, |(HistoryPolicy.law M hM (firstThen π a) s l h).toReal *
          f (History.last l h)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h : History S A l, (HistoryPolicy.law M hM (firstThen π a) s l h).toReal * B :=
        sum_le_sum fun h _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf _) ENNReal.toReal_nonneg
    _ = B := by rw [← sum_mul, sum_law_toReal hM π s a l, one_mul]

/-! ### The mean of the temporal differences -/

variable {γ : ℝ} (V : S → ℝ)

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- The temporal differences are bounded.
private lemma abs_tdError_le (ω : ℕ → S × A) (l : ℕ) :
    |tdError M γ V ω l| ≤ ∑ p : S × A × S, |M.reward p.1 p.2.1 + γ * V p.2.2 - V p.1| :=
  Finset.single_le_sum (f := fun p : S × A × S => |M.reward p.1 p.2.1 + γ * V p.2.2 - V p.1|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ ((ω l).1, (ω l).2, (ω (l + 1)).1))

omit [Fintype S] [Fintype A] [DecidableEq S] in
private lemma measurable_tdError [Finite S] [Finite A] (l : ℕ) :
    Measurable fun ω : ℕ → S × A => tdError M γ V ω l := by
  have e : (fun ω : ℕ → S × A => tdError M γ V ω l) = fun ω =>
      (fun p : History S A (l + 1) => M.reward (History.last l p.1) p.2.1 + γ * V p.2.2 -
        V (History.last l p.1)) (History.ofTrajectory ω (l + 1)) :=
    funext fun ω => step_eq_ofTrajectory (fun x b y => M.reward x b + γ * V y - V x) ω l
  rw [e]
  exact HistoryPolicy.measurable_comp_ofTrajectory (l + 1)
    (fun p : History S A (l + 1) => M.reward (History.last l p.1) p.2.1 + γ * V p.2.2 -
      V (History.last l p.1))

omit [DecidableEq S] in
private lemma integrable_tdError (l : ℕ) :
    Integrable (fun ω => tdError M γ V ω l) (pairLaw M hM π s a) :=
  Integrable.of_bound (measurable_tdError V l).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_tdError_le V ω l)

omit [Fintype A] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
-- `Q_V(x, b)` for `V = V^π - e`: `Q^π(x, b) - γ ∑ y, P(x, b, y) e(y)`.
private lemma qValue_eq (W : S → ℝ) (x : S) (b : A) :
    qValue M γ V x b = qValue M γ W x b - γ * ∑ y, M.prob x b y * (W y - V y) := by
  simp only [qValue, mul_sub, sum_sub_distrib]
  ring

omit [Fintype A] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
include hM in
-- The mean of a temporal difference over the next state.
private lemma sum_prob_mul_td (x : S) (b : A) (c : ℝ) :
    ∑ y, M.prob x b y * (M.reward x b + γ * V y - c) = qValue M γ V x b - c := by
  have h1 : ∑ y, M.prob x b y * (M.reward x b + γ * V y - c) =
      ∑ y, (M.reward x b * M.prob x b y + γ * (M.prob x b y * V y) - c * M.prob x b y) :=
    sum_congr rfl fun y _ => by ring
  rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hM.2, qValue]
  ring

omit [DecidableEq S] in
-- The mean of the first temporal difference.
private lemma integral_tdError_zero :
    ∫ ω, tdError M γ V ω 0 ∂pairLaw M hM π s a = qValue M γ V s a - V s := by
  have h := integral_step_zero hM π s a (fun x b y => M.reward x b + γ * V y - V x)
  change ∫ ω, M.reward (ω 0).1 (ω 0).2 + γ * V (ω 1).1 - V (ω 0).1 ∂pairLaw M hM π s a = _
  rw [h, sum_prob_mul_td hM V]

omit [DecidableEq S] in
-- After time `0`, the mean of a temporal difference is the mean of
-- `∑ b, π(b | x) Q_V(x, b) - V(x)`.
private lemma integral_tdError_succ (l : ℕ) :
    ∫ ω, tdError M γ V ω (l + 1) ∂pairLaw M hM π s a =
      ∫ ω, (∑ b, π.prob (ω (l + 1)).1 b * qValue M γ V (ω (l + 1)).1 b - V (ω (l + 1)).1)
        ∂pairLaw M hM π s a := by
  have h := integral_step_succ hM π s a l (fun x b y => M.reward x b + γ * V y - V x)
  change ∫ ω, M.reward (ω (l + 1)).1 (ω (l + 1)).2 + γ * V (ω (l + 2)).1 - V (ω (l + 1)).1
    ∂pairLaw M hM π s a = _
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sum_prob_mul_td hM V]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, π.sum_prob, one_mul]

omit [DecidableEq S] in
private lemma integrable_state (l : ℕ) (f : S → ℝ) :
    Integrable (fun ω => f (ω l).1) (pairLaw M hM π s a) := by
  classical
  rw [show (fun ω : ℕ → S × A => f (ω l).1) = fun ω =>
      (fun h : History S A l => f (History.last l h)) (History.ofTrajectory ω l) from
    funext fun ω => state_eq_ofTrajectory f ω l]
  exact HistoryPolicy.integrable_comp_ofTrajectory M hM (firstThen π a) s l
    (fun h : History S A l => f (History.last l h))

/-! ### The mean of the estimate -/

variable {lam : ℝ}

omit [DecidableEq S] in
-- The estimate is integrable, and its mean is the sum of the means of its terms.
private lemma integral_gae_eq_tsum (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Integrable (gae M γ lam V) (pairLaw M hM π s a) ∧
      ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
        ∑' l, (γ * lam) ^ l * ∫ ω, tdError M γ V ω l ∂pairLaw M hM π s a := by
  set q := γ * lam with hq
  have hq0 : 0 ≤ q := mul_nonneg hγ0 hl0
  have hq1 : q < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hl1) hγ1
  set C := ∑ p : S × A × S, |M.reward p.1 p.2.1 + γ * V p.2.2 - V p.1| with hC
  have hC0 : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  set F : ℕ → (ℕ → S × A) → ℝ := fun l ω => q ^ l * tdError M γ V ω l with hF
  have hFb : ∀ l ω, ‖F l ω‖ ≤ q ^ l * C := fun l ω => by
    rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 l)]
    exact mul_le_mul_of_nonneg_left (abs_tdError_le V ω l) (pow_nonneg hq0 l)
  have hFi : ∀ l, Integrable (F l) (pairLaw M hM π s a) := fun l =>
    (integrable_tdError hM π s a V l).const_mul _
  have hsum : Summable fun l => ∫ ω, ‖F l ω‖ ∂pairLaw M hM π s a := by
    refine Summable.of_nonneg_of_le (fun l => integral_nonneg fun ω => norm_nonneg _)
      (fun l => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_right C)
    calc ∫ ω, ‖F l ω‖ ∂pairLaw M hM π s a ≤ ∫ _ω, q ^ l * C ∂pairLaw M hM π s a :=
          integral_mono (hFi l).norm (integrable_const _) fun ω => hFb l ω
      _ = q ^ l * C := by rw [integral_const, probReal_univ, one_smul]
  have hptw : ∀ ω, Summable fun l => F l ω := fun ω =>
    summable_geom_mul hq0 hq1 (f := fun l => tdError M γ V ω l) fun l => abs_tdError_le V ω l
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable (gae M γ lam V) := by
      refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ l ∈ range n, F l ω)
        (fun n => Finset.measurable_sum _ fun l _ => measurable_const.mul
          (measurable_tdError V l)) ?_
      exact tendsto_pi_nhds.2 fun ω => (hptw ω).hasSum.tendsto_sum_nat
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C * (1 - q)⁻¹)
      (Filter.Eventually.of_forall fun ω => ?_)
    exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq1).mul_left C) fun l => by
      rw [mul_comm C]
      exact hFb l ω
  · have h := (hasSum_integral_of_summable_integral_norm hFi hsum).tsum_eq
    change ∫ ω, ∑' l, F l ω ∂pairLaw M hM π s a = _
    rw [← h]
    exact tsum_congr fun l => integral_const_mul _ _

-- The mean of the estimate, before the last rearrangement: with `u l` the mean of `e(x_l)`,
-- `adv + u 0 - (1 - λ) γ ∑ l, (γ λ)^l u (l + 1)`.
private lemma integral_gae_formula (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
      Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) -
        (1 - lam) * γ * ∑' l, (γ * lam) ^ l * ∫ ω, (stochValue M γ hM hγ0 hγ1 π (ω (l + 1)).1 -
          V (ω (l + 1)).1) ∂pairLaw M hM π s a := by
  set e : S → ℝ := fun x => stochValue M γ hM hγ0 hγ1 π x - V x with he
  set u : ℕ → ℝ := fun l => ∫ ω, e (ω l).1 ∂pairLaw M hM π s a with hu
  set q := γ * lam with hq
  have hq0 : 0 ≤ q := mul_nonneg hγ0 hl0
  have hq1 : q < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hl1) hγ1
  set B := ∑ x, |e x| with hB
  have heB : ∀ x, |e x| ≤ B := fun x =>
    Finset.single_le_sum (f := fun x => |e x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have huB : ∀ l, |u l| ≤ B := fun l => abs_integral_state_le hM π s a l heB
  -- the means of the temporal differences
  have hu1 : u 1 = ∑ y, M.prob s a y * e y := by
    have h := integral_step_zero hM π s a (fun _ _ y => e y)
    beta_reduce at h
    exact h
  have hm0 : ∫ ω, tdError M γ V ω 0 ∂pairLaw M hM π s a =
      Simplex.advantage hM hγ0 hγ1 π s a + u 0 - γ * u 1 := by
    rw [integral_tdError_zero, qValue_eq V (stochValue M γ hM hγ0 hγ1 π), hu1]
    have h0 : u 0 = e s := integral_state_zero hM π s a e
    rw [h0, Simplex.advantage, Simplex.stochQValue]
    simp only [he]
    ring
  have hmsucc : ∀ l, ∫ ω, tdError M γ V ω (l + 1) ∂pairLaw M hM π s a =
      u (l + 1) - γ * u (l + 2) := by
    intro l
    rw [integral_tdError_succ]
    set G : S → ℝ := fun x => ∑ b, π.prob x b * ∑ y, M.prob x b y * e y with hG
    have hpt : ∀ x, ∑ b, π.prob x b * qValue M γ V x b - V x = e x - γ * G x := fun x => by
      have h1 : ∀ b, π.prob x b * qValue M γ V x b =
          π.prob x b * qValue M γ (stochValue M γ hM hγ0 hγ1 π) x b -
            γ * (π.prob x b * ∑ y, M.prob x b y * e y) := fun b => by
        rw [qValue_eq V (stochValue M γ hM hγ0 hγ1 π)]
        ring
      rw [sum_congr rfl fun b _ => h1 b, sum_sub_distrib, ← mul_sum,
        ← Simplex.stochValue_eq hM hγ0 hγ1 π x]
      simp only [he, hG]
      ring
    have hu2 : u (l + 2) = ∫ ω, G (ω (l + 1)).1 ∂pairLaw M hM π s a := by
      have h := integral_step_succ hM π s a l (fun _ _ y => e y)
      beta_reduce at h
      exact h
    refine (integral_congr_ae (Filter.Eventually.of_forall
      fun ω : ℕ → S × A => hpt (ω (l + 1)).1)).trans ?_
    rw [integral_sub (integrable_state hM π s a (l + 1) e)
        ((integrable_state hM π s a (l + 1) G).const_mul γ), integral_const_mul, hu2]
  -- the sum
  rw [(integral_gae_eq_tsum hM π s a V hγ0 hγ1 hl0 hl1).2]
  set m : ℕ → ℝ := fun l => ∫ ω, tdError M γ V ω l ∂pairLaw M hM π s a with hm
  have hmB : ∀ l, |m l| ≤ |Simplex.advantage hM hγ0 hγ1 π s a| + B + γ * B := fun l => by
    have hγB : |γ * u (l + 1)| ≤ γ * B := by
      rw [abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (huB _) hγ0
    cases l with
    | zero =>
      simp only [hm, hm0]
      calc |Simplex.advantage hM hγ0 hγ1 π s a + u 0 - γ * u (0 + 1)|
          ≤ |Simplex.advantage hM hγ0 hγ1 π s a + u 0| + |γ * u (0 + 1)| := abs_sub _ _
        _ ≤ |Simplex.advantage hM hγ0 hγ1 π s a| + |u 0| + |γ * u (0 + 1)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith [huB 0]
    | succ l =>
      simp only [hm, hmsucc]
      have hγB' : |γ * u (l + 2)| ≤ γ * B := by
        rw [abs_mul, abs_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left (huB _) hγ0
      calc |u (l + 1) - γ * u (l + 2)| ≤ |u (l + 1)| + |γ * u (l + 2)| := abs_sub _ _
        _ ≤ _ := by linarith [huB (l + 1), abs_nonneg (Simplex.advantage hM hγ0 hγ1 π s a)]
  have hsm := summable_geom_mul hq0 hq1 hmB
  have hs1 := summable_geom_mul hq0 hq1 (f := fun l => u (l + 1)) fun l => huB (l + 1)
  have hs2 := summable_geom_mul hq0 hq1 (f := fun l => u (l + 2)) fun l => huB (l + 2)
  change ∑' l, q ^ l * m l = _
  rw [hsm.tsum_eq_zero_add]
  have hU : ∑' l, q ^ l * u (l + 1) = u 1 + q * ∑' l, q ^ l * u (l + 2) := by
    rw [hs1.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, zero_add]
    congr 1
    refine tsum_congr fun l => ?_
    rw [pow_succ]
    ring
  have hrest : ∑' l, q ^ (l + 1) * m (l + 1) =
      q * ∑' l, q ^ l * u (l + 1) - γ * q * ∑' l, q ^ l * u (l + 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub (hs1.mul_left q)
      (hs2.mul_left (γ * q))]
    refine tsum_congr fun l => ?_
    simp only [hm, hmsucc, pow_succ]
    ring
  have h0 : u 0 = e s := integral_state_zero hM π s a e
  have hm0' : m 0 = Simplex.advantage hM hγ0 hγ1 π s a + u 0 - γ * u 1 := hm0
  rw [pow_zero, one_mul, hm0', hrest, h0]
  change Simplex.advantage hM hγ0 hγ1 π s a + e s - γ * u 1 +
      (q * ∑' l, q ^ l * u (l + 1) - γ * q * ∑' l, q ^ l * u (l + 2)) =
    Simplex.advantage hM hγ0 hγ1 π s a + e s - (1 - lam) * γ * ∑' l, q ^ l * u (l + 1)
  rw [hU, hq]
  ring

/-- **The exact mean of the generalized advantage estimate.** Let a Markov decision process have
finitely many states and actions, rewards $r(x, b)$ and transition probabilities $P(y \mid x, b)$
that are nonnegative and sum to $1$ over $y$; let $\pi$ be a stationary stochastic policy,
$0 \le \gamma < 1$ and $0 \le \lambda \le 1$. Let $V^\pi$ be the value of $\pi$,
$Q^\pi(x, b) = r(x, b) + \gamma \sum_y P(y \mid x, b) V^\pi(y)$ its action value and
$A^\pi = Q^\pi - V^\pi$ its advantage. Let $V$ be any function of the state and $e = V^\pi - V$
its error. For a state $s$ and an action $a$, consider the random trajectory
$(x_0, a_0, x_1, a_1, \dots)$ with $x_0 = s$, $a_0 = a$, $x_{l+1}$ drawn from
$P(\cdot \mid x_l, a_l)$ and, for $l \ge 1$, $a_l$ drawn from $\pi(\cdot \mid x_l)$, and write
$E_{s,a}$ for the mean under its law. The generalized advantage estimate is
$\hat A = \sum_{l \ge 0} (\gamma\lambda)^l \delta_l$, with the temporal differences
$\delta_l = r(x_l, a_l) + \gamma V(x_{l+1}) - V(x_l)$. Then for all $s$ and $a$:

1. $\hat A$ is integrable;
2. $E_{s,a}[\hat A] = A^\pi(s, a) + e(s) - (1 - \lambda)\gamma
   \sum_{l \ge 0} (\gamma\lambda)^l E_{s,a}[e(x_{l+1})]$;
3. if $\lambda = 1$ or $V = V^\pi$, then $E_{s,a}[\hat A] - A^\pi(s, a)$ does not depend on $a$,
   and $\sum_a g(a) E_{s,a}[\hat A] = \sum_a g(a) A^\pi(s, a)$ for every $g$ with
   $\sum_a g(a) = 0$;
4. if $|e| \le B$ everywhere, then
   $|E_{s,a}[\hat A] - A^\pi(s, a) - e(s)| \le \frac{\gamma(1 - \lambda)}{1 - \gamma\lambda} B$;
5. if $V = V^\pi - c$ for a constant $c$, then
   $E_{s,a}[\hat A] = A^\pi(s, a) + c - \frac{\gamma(1 - \lambda)}{1 - \gamma\lambda} c$, so the
   bound of item 4 is attained.

So the bias of the estimate relative to $A^\pi(s, a)$ has two parts: $e(s)$, which does not depend
on the action, and a second part, at most $\gamma(1 - \lambda)/(1 - \gamma\lambda)$ times the
largest error of $V$, which vanishes for $\lambda = 1$.

Source: that for $\lambda = 1$, or for $V = V^\pi$, the bias of the estimate does not depend on the
action (item 3) is known: J. Schulman, P. Moritz, S. Levine, M. I. Jordan and P. Abbeel,
*High-Dimensional Continuous Control Using Generalized Advantage Estimation*, ICLR 2016 (not read;
unverified). Derived here: the exact mean for every $V$, the bound of item 4 and its attainment,
with their proofs. -/
theorem integral_gae_eq (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (∀ s a, Integrable (gae M γ lam V) (pairLaw M hM π s a)) ∧
    (∀ s a, ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
      Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) -
        (1 - lam) * γ * ∑' l, (γ * lam) ^ l * ∫ ω, (stochValue M γ hM hγ0 hγ1 π (ω (l + 1)).1 -
          V (ω (l + 1)).1) ∂pairLaw M hM π s a) ∧
    ((lam = 1 ∨ V = stochValue M γ hM hγ0 hγ1 π) → ∀ s,
      (∀ a a', ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a - Simplex.advantage hM hγ0 hγ1 π s a =
        ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a' - Simplex.advantage hM hγ0 hγ1 π s a') ∧
      ∀ g : A → ℝ, ∑ a, g a = 0 →
        ∑ a, g a * ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
          ∑ a, g a * Simplex.advantage hM hγ0 hγ1 π s a) ∧
    (∀ B, (∀ x, |stochValue M γ hM hγ0 hγ1 π x - V x| ≤ B) → ∀ s a,
      |∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a - Simplex.advantage hM hγ0 hγ1 π s a -
        (stochValue M γ hM hγ0 hγ1 π s - V s)| ≤ γ * (1 - lam) / (1 - γ * lam) * B) ∧
    (∀ c, (∀ x, V x = stochValue M γ hM hγ0 hγ1 π x - c) → ∀ s a,
      ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
        Simplex.advantage hM hγ0 hγ1 π s a + c - γ * (1 - lam) / (1 - γ * lam) * c) := by
  have hq0 : 0 ≤ γ * lam := mul_nonneg hγ0 hl0
  have hq1 : γ * lam < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hl1) hγ1
  have hF := fun s a => integral_gae_formula hM π s a V hγ0 hγ1 hl0 hl1
  refine ⟨fun s a => (integral_gae_eq_tsum hM π s a V hγ0 hγ1 hl0 hl1).1, hF, ?_, ?_, ?_⟩
  · intro h s
    have hfix : ∀ a, ∫ ω, gae M γ lam V ω ∂pairLaw M hM π s a =
        Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) := by
      intro a
      rw [hF s a]
      rcases h with h | h
      · rw [h]
        ring
      · subst h
        simp
    refine ⟨fun a a' => by rw [hfix a, hfix a']; ring, fun g hg => ?_⟩
    simp only [hfix, mul_add, sum_add_distrib, ← sum_mul, hg, zero_mul, add_zero]
  · intro B hB s a
    have hK : |∑' l, (γ * lam) ^ l * ∫ ω, (stochValue M γ hM hγ0 hγ1 π (ω (l + 1)).1 -
        V (ω (l + 1)).1) ∂pairLaw M hM π s a| ≤ (1 - γ * lam)⁻¹ * B := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq1).mul_right B)
        fun l => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hq0 l)]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_state_le hM π s a (l + 1)
          (f := fun x => stochValue M γ hM hγ0 hγ1 π x - V x) hB) (pow_nonneg hq0 l)
    rw [hF s a]
    set K := ∑' l, (γ * lam) ^ l * ∫ ω, (stochValue M γ hM hγ0 hγ1 π (ω (l + 1)).1 -
      V (ω (l + 1)).1) ∂pairLaw M hM π s a with hKdef
    have h1 : 0 ≤ (1 - lam) * γ := mul_nonneg (by linarith) hγ0
    calc |Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) -
          (1 - lam) * γ * K - Simplex.advantage hM hγ0 hγ1 π s a -
          (stochValue M γ hM hγ0 hγ1 π s - V s)|
        = (1 - lam) * γ * |K| := by
          rw [show Simplex.advantage hM hγ0 hγ1 π s a + (stochValue M γ hM hγ0 hγ1 π s - V s) -
            (1 - lam) * γ * K - Simplex.advantage hM hγ0 hγ1 π s a -
            (stochValue M γ hM hγ0 hγ1 π s - V s) = -((1 - lam) * γ * K) by ring,
            abs_neg, abs_mul, abs_of_nonneg h1]
      _ ≤ (1 - lam) * γ * ((1 - γ * lam)⁻¹ * B) := mul_le_mul_of_nonneg_left hK h1
      _ = γ * (1 - lam) / (1 - γ * lam) * B := by ring
  · intro c hc s a
    have he : ∀ x, stochValue M γ hM hγ0 hγ1 π x - V x = c := fun x => by rw [hc x]; ring
    rw [hF s a]
    simp only [he, integral_const, probReal_univ, one_smul]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.GeneralizedAdvantage
