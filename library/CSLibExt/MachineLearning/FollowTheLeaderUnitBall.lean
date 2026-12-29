/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FollowTheRegularizedLeader
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
import MathlibExt.Probability.KernelMeanEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Follow the leader on the unit ball

Follow the leader plays in every round what would have been best so far. How large is its regret for
linear losses on the closed unit ball of a real inner product space?

The losses are the linear functions $u \mapsto \langle f_t, u \rangle$ of the rounds
$t = 0, 1, \dots$, on the closed unit ball $B = \{u : \|u\| \le 1\}$, and
$\Theta_t = f_0 + \dots + f_{t-1}$, with $\Theta_0 = 0$. The leader plays
$x_t = -\Theta_t/\|\Theta_t\|$ when $\Theta_t \ne 0$ and any point of $B$ otherwise. The regret
after $n$ rounds is $R_n = \sum_{t < n} \langle f_t, x_t \rangle - \min_{u \in B}
\langle \Theta_n, u \rangle$, and $r_t = \|\Theta_{t+1}\| - \|\Theta_t\| + \langle f_t, x_t \rangle$
is the term of round $t$.

* `lossSum`: the sum $\Theta_t$ of the losses of the first $t$ rounds.
* `IsLeaderRun`: a sequence of points played by the leader.
* `regret`: the regret $R_n$.
* `alternatingLoss`: the losses $e/2, -e, e, -e, \dots$.
* `isLeaderRun_iff_and_regret_eq`: the runs of the leader are exactly the sequences of points of
  $B$ in which $x_t$ minimizes $\langle \Theta_t, \cdot \rangle$ over $B$, the runs of follow the
  regularized leader on $B$ with the regularizer $0$; and
  $R_n = \sum_{t < n} \langle f_t, x_t \rangle + \|\Theta_n\|$ for every sequence $x$.
* `regret_eq_sum_terms`: for a run of the leader, $R_n = \sum_{t < n} r_t$, with
  $r_t = \|\Theta_{t+1}\| + \langle \Theta_{t+1}, x_t \rangle \ge 0$; $r_t \le
  \|f_t\|^2/(2\|\Theta_t\|)$ when $\Theta_t \ne 0$, and $r_t = \|f_t\| + \langle f_t, x_t \rangle
  \le 2\|f_t\|$ when $\Theta_t = 0$.
* `regret_le_log`: for a run of the leader, $n \ge 1$, $\|f_t\| \le G$ for $t < n$, $L > 0$ and
  $\|\Theta_t\| \ge L t$ for $1 \le t < n$, $R_n \le 2G + (G^2/(2L))(1 + \log n)$.
* `regret_alternatingLoss`: for $\|e\| = 1$ and the losses $e/2, -e, e, -e, \dots$,
  $\|\Theta_t\| = 1/2$ for $t \ge 1$, and every run of the leader has, for $n \ge 1$,
  $R_n = n - 1/2 + \langle e, x_0 \rangle/2$, so $n - 1 \le R_n \le n$.
* `interval_leader`: on the real line, whose closed unit ball is $[-1, 1]$, for a run of the leader
  and $\Theta_t \ne 0$, $x_t = -1$ if $\Theta_t > 0$ and $x_t = 1$ if $\Theta_t < 0$, and
  $r_t = 0$ if $\Theta_t \Theta_{t+1} \ge 0$ and $r_t = 2|\Theta_{t+1}|$ otherwise.

**Reading.** When the losses have norms at most $G$ and the sum of the first $t$ losses has norm
at least $L t$ for some $L > 0$, that is, when the average loss stays at a distance at least $L$
from $0$, the regret of the leader on the ball grows at most like $\log n$. When the sums stay
bounded, the regret can grow linearly: for $\|e\| = 1$ and the losses $e/2, -e, e, \dots$ the sums
have norm $1/2$, and every run of the leader has a regret between $n - 1$ and $n$ after $n \ge 1$
rounds, whatever point it plays in round $0$. On the real line, whenever the sum of the past losses
is not $0$, the leader plays an end point of $[-1, 1]$, and the term of the round is $0$ unless the
sum changes sign. Other curved sets are not treated.

## References

* R. Huang, T. Lattimore, A. György and Cs. Szepesvári, *Following the leader and fast rates in
  linear prediction: curved constraint sets and other regularities*, Advances in Neural Information
  Processing Systems 29 (NIPS 2016).
* S. Shalev-Shwartz, *Online Learning and Online Convex Optimization*, Foundations and Trends in
  Machine Learning 4 (2012).
-/

@[expose] public section

namespace Cslib.MachineLearning.FollowTheLeaderUnitBall

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.FollowTheRegularizedLeader MathlibExt.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The sum of the losses of the first $t$ rounds.** For vectors $f_0, f_1, \dots$ of a real
inner product space and $t \in \mathbb N$, $\Theta_t = f_0 + \dots + f_{t-1}$, with $\Theta_0 = 0$.

Source: introduced here as notation. -/
def lossSum (f : ℕ → E) (t : ℕ) : E :=
  ∑ s ∈ range t, f s

/-- **A run of follow the leader on the closed unit ball for linear losses.** Let $E$ be a real
inner product space, $f_0, f_1, \dots \in E$ the losses, the loss of a point $u$ in round $t$ being
$\langle f_t, u \rangle$, and $\Theta_t = f_0 + \dots + f_{t-1}$. A sequence $x_0, x_1, \dots$ of
points of $E$ is a run of the leader when, for every $t$, $\|x_t\| \le 1$ and
$x_t = -\Theta_t/\|\Theta_t\|$ whenever $\Theta_t \ne 0$; when $\Theta_t = 0$, $x_t$ may be any
point of the closed unit ball.

Source: the algorithm follow the leader for linear losses is in S. Shalev-Shwartz, *Online Learning
and Online Convex Optimization*, Foundations and Trends in Machine Learning 4 (2012). On curved
constraint sets, of which the closed unit ball is one, follow the leader is studied by R. Huang, T.
Lattimore, A. György and Cs. Szepesvári, *Following the leader and fast rates in linear prediction:
curved constraint sets and other regularities*, Advances in Neural Information Processing Systems 29
(NIPS 2016). Written here as the explicit point $-\Theta_t/\|\Theta_t\|$, with any point of the ball
allowed when the sum of the losses is $0$. -/
def IsLeaderRun (f x : ℕ → E) : Prop :=
  ∀ t, ‖x t‖ ≤ 1 ∧ (lossSum f t ≠ 0 → x t = -(‖lossSum f t‖⁻¹ • lossSum f t))

/-- **The regret on the closed unit ball after $n$ rounds of linear losses.** Let $E$ be a real
inner product space, $f_0, f_1, \dots \in E$ the losses, $x_0, x_1, \dots \in E$ the points played
and $\Theta_n = f_0 + \dots + f_{n-1}$. The regret after $n$ rounds is
$$R_n = \sum_{t < n} \langle f_t, x_t \rangle - \inf_{\|u\| \le 1} \langle \Theta_n, u \rangle,$$
the total loss of the points played minus the least total loss of a fixed point of the closed unit
ball.

Source: the regret of online linear optimization, as in S. Shalev-Shwartz, *Online Learning and
Online Convex Optimization*, Foundations and Trends in Machine Learning 4 (2012), for the closed
unit ball. Introduced here: this notation. -/
noncomputable def regret (f x : ℕ → E) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, ⟪f t, x t⟫_ℝ - sInf ((fun u => ⟪lossSum f n, u⟫_ℝ) '' Metric.closedBall 0 1)

/-- **The losses $e/2, -e, e, -e, \dots$.** For a vector $e$ of a real inner product space, the
loss of round $0$ is $e/2$ and the loss of round $t \ge 1$ is $(-1)^t e$.

Source: for the interval $[-1, 1]$, up to the sign, these are the losses of an example of S.
Shalev-Shwartz, *Online Learning and Online Convex Optimization*, Foundations and Trends in Machine
Learning 4 (2012). Introduced here: the losses along a vector $e$. -/
noncomputable def alternatingLoss (e : E) (t : ℕ) : E :=
  if t = 0 then (1 / 2 : ℝ) • e else (-1 : ℝ) ^ t • e

omit [InnerProductSpace ℝ E] in
-- One more round adds its loss to the sum of the losses.
private theorem lossSum_succ (f : ℕ → E) (t : ℕ) : lossSum f (t + 1) = lossSum f t + f t :=
  sum_range_succ f t

omit [InnerProductSpace ℝ E] in
-- No round, no loss.
private theorem lossSum_zero (f : ℕ → E) : lossSum f 0 = 0 :=
  sum_range_zero f

-- The value of `⟪v, ·⟫` at `-v / ‖v‖`, which is `0` for `v = 0`.
private theorem inner_neg_normalize (v : E) : ⟪v, -(‖v‖⁻¹ • v)⟫_ℝ = -‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

-- The point `-v / ‖v‖` lies in the closed unit ball.
private theorem norm_neg_normalize_le (v : E) : ‖-(‖v‖⁻¹ • v)‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

-- The least value of `⟪v, ·⟫` on the closed unit ball is `-‖v‖`: the maximum of a linear function
-- on the ball, for `-v`.
private theorem isLeast_inner (v : E) :
    IsLeast ((fun u => ⟪v, u⟫_ℝ) '' Metric.closedBall 0 1) (-‖v‖) := by
  have h := MathlibExt.Probability.KernelMeanEmbedding.isGreatest_inner_closedBall (-v)
  rw [norm_neg] at h
  obtain ⟨⟨u, hu, hval⟩, hub⟩ := h
  refine ⟨⟨u, hu, ?_⟩, ?_⟩
  · have h1 : ⟪u, -v⟫_ℝ = ‖v‖ := hval
    rw [inner_neg_right, real_inner_comm] at h1
    change ⟪v, u⟫_ℝ = -‖v‖
    linarith
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ⟪w, -v⟫_ℝ ≤ ‖v‖ := hub ⟨w, hw, rfl⟩
    rw [inner_neg_right, real_inner_comm] at h1
    change -‖v‖ ≤ ⟪v, w⟫_ℝ
    linarith

-- For `v ≠ 0`, the only point of the closed unit ball where `⟪v, ·⟫` equals `-‖v‖` is `-v / ‖v‖`.
private theorem eq_of_inner_eq_neg_norm {v u : E} (hv : v ≠ 0) (hu : ‖u‖ ≤ 1)
    (h : ⟪v, u⟫_ℝ = -‖v‖) : u = -(‖v‖⁻¹ • v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hw : ‖u + ‖v‖⁻¹ • v‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hn, show ‖v‖⁻¹ * -‖v‖ = -1 by field_simp]
    have : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  have h0 : ‖u + ‖v‖⁻¹ • v‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u + ‖v‖⁻¹ • v)]) (norm_nonneg _)
  rw [norm_eq_zero] at h0
  rw [eq_neg_iff_add_eq_zero]
  exact h0

-- The cumulative objective of follow the regularized leader with the regularizer `0` and the
-- linear losses is `⟪Θ_t, y⟫`.
private theorem cumObj_eq (f : ℕ → E) (t : ℕ) (y : E) :
    cumObj 0 (fun t y => ⟪f t, y⟫_ℝ) t y = ⟪lossSum f t, y⟫_ℝ := by
  simp only [cumObj, Pi.zero_apply, zero_add, lossSum, sum_inner]

-- A point played by the leader gives `⟪Θ_t, x_t⟫ = -‖Θ_t‖`.
private theorem IsLeaderRun.inner_eq {f x : ℕ → E} (hx : IsLeaderRun f x) (t : ℕ) :
    ⟪lossSum f t, x t⟫_ℝ = -‖lossSum f t‖ := by
  by_cases h : lossSum f t = 0
  · simp [h]
  · rw [(hx t).2 h, inner_neg_normalize]

/-- **On the closed unit ball, with linear losses, the runs of the leader are the sequences of
points that minimize the sum of the past losses, and the regret is the total loss of the points
played plus the norm of the sum of the losses.** Let $E$ be a real inner product space,
$f_0, f_1, \dots \in E$ the losses, the loss of a point $u$ in round $t$ being
$\langle f_t, u \rangle$, $\Theta_t = f_0 + \dots + f_{t-1}$ and $B = \{u : \|u\| \le 1\}$. Then:

1. a sequence $x_0, x_1, \dots \in E$ satisfies $\|x_t\| \le 1$ for every $t$ and
   $x_t = -\Theta_t/\|\Theta_t\|$ whenever $\Theta_t \ne 0$ if and only if, for every $t$,
   $x_t \in B$ and $\langle \Theta_t, x_t \rangle \le \langle \Theta_t, u \rangle$ for every
   $u \in B$;
2. for every sequence $x_0, x_1, \dots \in E$ and every $n$,
   $\sum_{t < n} \langle f_t, x_t \rangle - \inf_{u \in B} \langle \Theta_n, u \rangle =
   \sum_{t < n} \langle f_t, x_t \rangle + \|\Theta_n\|$.

Source: the least value $-\|\Theta_n\|$ of $\langle \Theta_n, \cdot \rangle$ on $B$ is the
Cauchy–Schwarz inequality with its equality case. Derived here: items 1 and 2 in this form, with
their proofs. -/
theorem isLeaderRun_iff_and_regret_eq (f : ℕ → E) :
    (∀ x, IsLeaderRun f x ↔ IsFTRLRun (Metric.closedBall 0 1) 0 (fun t y => ⟪f t, y⟫_ℝ) x) ∧
    ∀ x n, regret f x n = ∑ t ∈ range n, ⟪f t, x t⟫_ℝ + ‖lossSum f n‖ := by
  refine ⟨fun x => ⟨fun hx t => ?_, fun hx t => ?_⟩, fun x n => ?_⟩
  · refine ⟨mem_closedBall_zero_iff.mpr (hx t).1, isMinOn_iff.mpr fun y hy => ?_⟩
    simp only [cumObj_eq, hx.inner_eq t]
    exact (isLeast_inner (lossSum f t)).2 ⟨y, hy, rfl⟩
  · obtain ⟨hmem, hmin⟩ := hx t
    refine ⟨mem_closedBall_zero_iff.mp hmem, fun h => ?_⟩
    have hle := isMinOn_iff.mp hmin (-(‖lossSum f t‖⁻¹ • lossSum f t))
      (mem_closedBall_zero_iff.mpr (norm_neg_normalize_le _))
    simp only [cumObj_eq, inner_neg_normalize] at hle
    have hge := (isLeast_inner (lossSum f t)).2 ⟨x t, hmem, rfl⟩
    exact eq_of_inner_eq_neg_norm h (mem_closedBall_zero_iff.mp hmem) (le_antisymm hle hge)
  · rw [regret, (isLeast_inner (lossSum f n)).csInf_eq, sub_neg_eq_add]

/-- **For a run of follow the leader on the closed unit ball with linear losses, the regret is the
sum of the round terms $\|\Theta_{t+1}\| - \|\Theta_t\| + \langle f_t, x_t \rangle =
\|\Theta_{t+1}\| + \langle \Theta_{t+1}, x_t \rangle$; each term is nonnegative, at most
$\|f_t\|^2/(2\|\Theta_t\|)$ when $\Theta_t \ne 0$, and at most $2\|f_t\|$ when $\Theta_t = 0$.**
Let $E$ be a real inner product space, $f_0, f_1, \dots \in E$ the losses, the loss of a point $u$
in round $t$ being $\langle f_t, u \rangle$, and $\Theta_t = f_0 + \dots + f_{t-1}$. Let
$x_0, x_1, \dots \in E$ satisfy $\|x_t\| \le 1$ and $x_t = -\Theta_t/\|\Theta_t\|$ whenever
$\Theta_t \ne 0$, let $R_n = \sum_{t < n} \langle f_t, x_t \rangle - \inf_{\|u\| \le 1}
\langle \Theta_n, u \rangle$ and $r_t = \|\Theta_{t+1}\| - \|\Theta_t\| + \langle f_t, x_t \rangle$.
Then:

1. $R_n = \sum_{t < n} r_t$ for every $n$;
2. $r_t = \|\Theta_{t+1}\| + \langle \Theta_{t+1}, x_t \rangle$ for every $t$;
3. $r_t \ge 0$ for every $t$;
4. $r_t \le \|f_t\|^2/(2\|\Theta_t\|)$ for every $t$ with $\Theta_t \ne 0$;
5. $r_t = \|f_t\| + \langle f_t, x_t \rangle$ and $\|f_t\| + \langle f_t, x_t \rangle \le 2\|f_t\|$
   for every $t$ with $\Theta_t = 0$.

Source: in substance, the regret of follow the leader as a sum over the rounds of the change of the
leader (items 1 and 2) and the bound of one round on curved constraint sets (item 4) are in R.
Huang, T. Lattimore, A. György and Cs. Szepesvári, *Following the leader and fast rates in linear
prediction: curved constraint sets and other regularities*, Advances in Neural Information
Processing Systems 29 (NIPS 2016). Derived here: items 3 and 5, and the form of items 1, 2 and 4 on
the unit ball. -/
theorem regret_eq_sum_terms {f x : ℕ → E} (hx : IsLeaderRun f x) :
    (∀ n, regret f x n =
      ∑ t ∈ range n, (‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ)) ∧
    (∀ t, ‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ =
      ‖lossSum f (t + 1)‖ + ⟪lossSum f (t + 1), x t⟫_ℝ) ∧
    (∀ t, 0 ≤ ‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ) ∧
    (∀ t, lossSum f t ≠ 0 → ‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ ≤
      ‖f t‖ ^ 2 / (2 * ‖lossSum f t‖)) ∧
    ∀ t, lossSum f t = 0 → ‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ =
      ‖f t‖ + ⟪f t, x t⟫_ℝ ∧ ‖f t‖ + ⟪f t, x t⟫_ℝ ≤ 2 * ‖f t‖ := by
  have h2 : ∀ t, ‖lossSum f (t + 1)‖ - ‖lossSum f t‖ + ⟪f t, x t⟫_ℝ =
      ‖lossSum f (t + 1)‖ + ⟪lossSum f (t + 1), x t⟫_ℝ := by
    intro t
    have h := hx.inner_eq t
    rw [lossSum_succ, inner_add_left, h]
    ring
  refine ⟨fun n => ?_, h2, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have key := regret_eq (0 : E → ℝ) (fun t y => ⟪f t, y⟫_ℝ) x (x n) n
    simp only [Pi.zero_apply, sub_self, zero_add, add_zero, cumObj_eq] at key
    have hl : ∑ t ∈ range n, (⟪f t, x t⟫_ℝ - ⟪f t, x n⟫_ℝ) =
        ∑ t ∈ range n, ⟪f t, x t⟫_ℝ + ‖lossSum f n‖ := by
      have hs : ∑ t ∈ range n, ⟪f t, x n⟫_ℝ = ⟪lossSum f n, x n⟫_ℝ := by
        rw [lossSum, sum_inner]
      rw [sum_sub_distrib, hs, hx.inner_eq n]
      ring
    rw [(isLeaderRun_iff_and_regret_eq f).2 x n, ← hl, key]
    refine sum_congr rfl fun t _ => ?_
    rw [hx.inner_eq (t + 1), h2 t]
    ring
  · rw [h2 t]
    have h1 := abs_real_inner_le_norm (lossSum f (t + 1)) (x t)
    have h3 : ‖lossSum f (t + 1)‖ * ‖x t‖ ≤ ‖lossSum f (t + 1)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (hx t).1
    have h4 := neg_abs_le ⟪lossSum f (t + 1), x t⟫_ℝ
    linarith
  · have hxt := (hx t).2 ht
    rw [lossSum_succ, hxt]
    have ha : 0 < ‖lossSum f t‖ := norm_pos_iff.mpr ht
    have hsq : ‖lossSum f t + f t‖ ^ 2 =
        ‖lossSum f t‖ ^ 2 + 2 * ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 := norm_add_sq_real _ _
    have hinner : ⟪f t, -(‖lossSum f t‖⁻¹ • lossSum f t)⟫_ℝ =
        -(⟪lossSum f t, f t⟫_ℝ / ‖lossSum f t‖) := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
      field_simp
    rw [hinner]
    have hcs := abs_real_inner_le_norm (lossSum f t) (f t)
    have hp : -(‖lossSum f t‖ * ‖f t‖) ≤ ⟪lossSum f t, f t⟫_ℝ := by
      linarith [neg_abs_le ⟪lossSum f t, f t⟫_ℝ]
    have hN : 0 ≤ ‖lossSum f t‖ ^ 2 + ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (‖lossSum f t‖ - ‖f t‖ / 2), norm_nonneg (f t)]
    have hkey : ‖lossSum f t + f t‖ * ‖lossSum f t‖ ≤
        ‖lossSum f t‖ ^ 2 + ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2 := by
      have hsq2 : (‖lossSum f t + f t‖ * ‖lossSum f t‖) ^ 2 ≤
          (‖lossSum f t‖ ^ 2 + ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2) ^ 2 := by
        rw [mul_pow, hsq]
        nlinarith [sq_nonneg (⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2)]
      exact (pow_le_pow_iff_left₀ (by positivity) hN two_ne_zero).mp hsq2
    have hle : ‖lossSum f t + f t‖ ≤
        (‖lossSum f t‖ ^ 2 + ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2) / ‖lossSum f t‖ :=
      (le_div_iff₀ ha).mpr hkey
    have he : (‖lossSum f t‖ ^ 2 + ⟪lossSum f t, f t⟫_ℝ + ‖f t‖ ^ 2 / 2) / ‖lossSum f t‖ -
        ‖lossSum f t‖ - ⟪lossSum f t, f t⟫_ℝ / ‖lossSum f t‖ =
        ‖f t‖ ^ 2 / (2 * ‖lossSum f t‖) := by
      field_simp
      ring
    linarith
  · rw [lossSum_succ, ht, zero_add, norm_zero, sub_zero]
    refine ⟨rfl, ?_⟩
    have h1 := real_inner_le_norm (f t) (x t)
    have h3 : ‖f t‖ * ‖x t‖ ≤ ‖f t‖ := mul_le_of_le_one_right (norm_nonneg _) (hx t).1
    linarith

/-- **For a run of follow the leader on the closed unit ball with linear losses of norm at most
$G$ whose sums satisfy $\|\Theta_t\| \ge L t$ for $1 \le t < n$, with $L > 0$ and $n \ge 1$, the
regret after $n$ rounds is at most $2G + (G^2/(2L))(1 + \log n)$.** Let $E$ be a real inner product
space, $f_0, f_1, \dots \in E$ the losses, the loss of a point $u$ in round $t$ being
$\langle f_t, u \rangle$, and $\Theta_t = f_0 + \dots + f_{t-1}$. Let $x_0, x_1, \dots \in E$
satisfy $\|x_t\| \le 1$ and $x_t = -\Theta_t/\|\Theta_t\|$ whenever $\Theta_t \ne 0$, and let
$R_n = \sum_{t < n} \langle f_t, x_t \rangle - \inf_{\|u\| \le 1} \langle \Theta_n, u \rangle$. Let
$n \ge 1$, $G$ and $L > 0$ be real numbers with $\|f_t\| \le G$ for every $t < n$ and
$\|\Theta_t\| \ge L t$ for every $t$ with $1 \le t < n$. Then
$$R_n \le 2G + \frac{G^2}{2L} (1 + \log n).$$

Source: in substance, the logarithmic regret of follow the leader on curved constraint sets when
the average loss stays at a distance at least $L$ from $0$ is a result of R. Huang, T. Lattimore,
A. György and Cs. Szepesvári, *Following the leader and fast rates in linear prediction: curved
constraint sets and other regularities*, Advances in Neural Information Processing Systems 29
(NIPS 2016). Derived here: this form, with the constants and the hypothesis for the rounds
$t < n$ only, with its proof. -/
theorem regret_le_log {f x : ℕ → E} (hx : IsLeaderRun f x) {n : ℕ} (hn : 1 ≤ n) {G L : ℝ}
    (hG : ∀ t < n, ‖f t‖ ≤ G) (hL : 0 < L)
    (hΘ : ∀ t, 1 ≤ t → t < n → L * t ≤ ‖lossSum f t‖) :
    regret f x n ≤ 2 * G + G ^ 2 / (2 * L) * (1 + Real.log n) := by
  obtain ⟨h1, -, -, h4, h5⟩ := regret_eq_sum_terms hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h1, sum_range_succ']
  have hfirst := h5 0 (lossSum_zero f)
  have hG0 := hG 0 (by omega)
  have hlater : ∀ t ∈ range m,
      ‖lossSum f (t + 1 + 1)‖ - ‖lossSum f (t + 1)‖ + ⟪f (t + 1), x (t + 1)⟫_ℝ ≤
        G ^ 2 / (2 * L) * (1 / ((t : ℝ) + 1)) := by
    intro t ht
    rw [mem_range] at ht
    have hpos : L * ((t + 1 : ℕ) : ℝ) ≤ ‖lossSum f (t + 1)‖ := hΘ (t + 1) (by omega) (by omega)
    push_cast at hpos
    have hLt : 0 < L * ((t : ℝ) + 1) := by positivity
    have hne : lossSum f (t + 1) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hpos
      linarith
    refine (h4 (t + 1) hne).trans ?_
    have hf := hG (t + 1) (by omega)
    have hf2 : ‖f (t + 1)‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    calc ‖f (t + 1)‖ ^ 2 / (2 * ‖lossSum f (t + 1)‖) ≤ G ^ 2 / (2 * (L * ((t : ℝ) + 1))) :=
          div_le_div₀ (sq_nonneg G) hf2 (by positivity) (by linarith)
      _ = G ^ 2 / (2 * L) * (1 / ((t : ℝ) + 1)) := by
          field_simp
  have hsum := sum_le_sum hlater
  rw [← mul_sum] at hsum
  have hharm : ∑ t ∈ range m, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log ((m + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · refine (OnlineGradientDescentStronglyConvex.harmonic_sum_le_one_add_log m hm).trans ?_
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have : Real.log m ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log hm' (by push_cast; linarith)
      linarith
  have hc : 0 ≤ G ^ 2 / (2 * L) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hharm hc
  linarith [hfirst.1, hfirst.2]

-- For `t ≥ 1` the sum of the first `t` losses `e/2, -e, e, …` is `(-1)^(t+1) e/2`.
private theorem lossSum_alternatingLoss (e : E) (t : ℕ) (ht : 1 ≤ t) :
    lossSum (alternatingLoss e) t = ((-1 : ℝ) ^ (t + 1) / 2) • e := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [lossSum, sum_range_one]
    simp [alternatingLoss]
  | succ t ht ih =>
    have h0 : t ≠ 0 := by omega
    rw [lossSum_succ, ih]
    simp only [alternatingLoss, h0, ↓reduceIte]
    rw [← add_smul]
    congr 1
    ring

/-- **For a unit vector $e$ and the losses $e/2, -e, e, -e, \dots$ on the closed unit ball, the sums
of the losses have norm $1/2$, and every run of follow the leader has regret
$n - 1/2 + \langle e, x_0 \rangle/2$, between $n - 1$ and $n$, after $n \ge 1$ rounds.** Let $E$ be
a real inner product space and $e \in E$ with $\|e\| = 1$. The loss of round $0$ is $f_0 = e/2$
and the loss of round $t \ge 1$ is $f_t = (-1)^t e$, the loss of a point $u$ in round $t$ being
$\langle f_t, u \rangle$; let $\Theta_t = f_0 + \dots + f_{t-1}$. Let $x_0, x_1, \dots \in E$
satisfy $\|x_t\| \le 1$ and $x_t = -\Theta_t/\|\Theta_t\|$ whenever $\Theta_t \ne 0$, and let
$R_n = \sum_{t < n} \langle f_t, x_t \rangle - \inf_{\|u\| \le 1} \langle \Theta_n, u \rangle$.
Then:

1. $\|\Theta_t\| = 1/2$ for every $t \ge 1$;
2. $R_n = n - 1/2 + \langle e, x_0 \rangle/2$ for every $n \ge 1$;
3. $n - 1 \le R_n \le n$ for every $n \ge 1$.

Source: for the interval $[-1, 1]$, up to the sign, this sequence and the linear regret of follow
the leader are the example of S. Shalev-Shwartz, *Online Learning and Online Convex Optimization*,
Foundations and Trends in Machine Learning 4 (2012). Derived here: the exact regret for every
choice of the point $x_0$ played when the sum of the losses is $0$, and the unit ball of any real
inner product space, with their proofs. -/
theorem regret_alternatingLoss {e : E} (he : ‖e‖ = 1) {x : ℕ → E}
    (hx : IsLeaderRun (alternatingLoss e) x) :
    (∀ t, 1 ≤ t → ‖lossSum (alternatingLoss e) t‖ = 1 / 2) ∧
    ∀ n, 1 ≤ n → regret (alternatingLoss e) x n = n - 1 / 2 + ⟪e, x 0⟫_ℝ / 2 ∧
      (n : ℝ) - 1 ≤ regret (alternatingLoss e) x n ∧ regret (alternatingLoss e) x n ≤ n := by
  have hnorm : ∀ t, 1 ≤ t → ‖lossSum (alternatingLoss e) t‖ = 1 / 2 := by
    intro t ht
    rw [lossSum_alternatingLoss e t ht, norm_smul, he, mul_one, norm_div, norm_pow, norm_neg,
      norm_one, one_pow]
    norm_num
  have hloss : ∀ t, 1 ≤ t → ⟪alternatingLoss e t, x t⟫_ℝ = 1 := by
    intro t ht
    have hne : lossSum (alternatingLoss e) t ≠ 0 := by
      intro h
      have h' := hnorm t ht
      rw [h, norm_zero] at h'
      norm_num at h'
    have hsq : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have h0 : t ≠ 0 := by omega
    rw [(hx t).2 hne, hnorm t ht, lossSum_alternatingLoss e t ht]
    simp only [alternatingLoss, h0, ↓reduceIte]
    rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, pow_succ]
    linear_combination hsq
  refine ⟨hnorm, fun n hn => ?_⟩
  have hreg : regret (alternatingLoss e) x n = n - 1 / 2 + ⟪e, x 0⟫_ℝ / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [(isLeaderRun_iff_and_regret_eq _).2 x, sum_range_succ', hnorm (m + 1) hn,
      sum_congr rfl fun t _ => hloss (t + 1) (by omega)]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, alternatingLoss, ↓reduceIte,
      real_inner_smul_left]
    push_cast
    ring
  have hcs : |⟪e, x 0⟫_ℝ| ≤ 1 := by
    have h1 := abs_real_inner_le_norm e (x 0)
    rw [he, one_mul] at h1
    exact h1.trans (hx 0).1
  rw [hreg]
  exact ⟨rfl, by linarith [neg_abs_le ⟪e, x 0⟫_ℝ], by linarith [le_abs_self ⟪e, x 0⟫_ℝ]⟩

/-- **On the real line, whose closed unit ball is $[-1, 1]$, a run of follow the leader plays the
end point opposite to the sign of the sum of the losses when this sum is not $0$, and the term of
such a round is $0$ when the sum keeps its sign or becomes $0$, and twice the absolute value of the
new sum when the sign changes.** Let $f_0, f_1, \dots$ be real numbers, the loss of a point
$u \in [-1, 1]$ in round $t$ being $f_t u$, and $\Theta_t = f_0 + \dots + f_{t-1}$. Let
$x_0, x_1, \dots$ be real numbers with $|x_t| \le 1$ and $x_t = -\Theta_t/|\Theta_t|$ whenever
$\Theta_t \ne 0$. Then, for every $t$ with $\Theta_t \ne 0$:

1. $x_t = -1$ if $\Theta_t > 0$, and $x_t = 1$ if $\Theta_t < 0$;
2. $|\Theta_{t+1}| - |\Theta_t| + f_t x_t$ is $0$ if $\Theta_t \Theta_{t+1} \ge 0$, and
   $2|\Theta_{t+1}|$ if $\Theta_t \Theta_{t+1} < 0$.

Source: derived here. -/
theorem interval_leader {f x : ℕ → ℝ} (hx : IsLeaderRun f x) {t : ℕ} (ht : lossSum f t ≠ 0) :
    x t = (if 0 < lossSum f t then -1 else 1) ∧
    |lossSum f (t + 1)| - |lossSum f t| + f t * x t =
      if 0 ≤ lossSum f t * lossSum f (t + 1) then 0 else 2 * |lossSum f (t + 1)| := by
  have hxt := (hx t).2 ht
  rw [Real.norm_eq_abs, smul_eq_mul] at hxt
  have hx' : x t = if 0 < lossSum f t then -1 else 1 := by
    rw [hxt]
    rcases lt_or_gt_of_ne ht with h | h
    · have h' : ¬ 0 < lossSum f t := not_lt.mpr h.le
      simp only [h', ↓reduceIte, abs_of_neg h]
      field_simp
    · simp only [h, ↓reduceIte, abs_of_pos h]
      field_simp
  refine ⟨hx', ?_⟩
  rw [lossSum_succ, hx']
  rcases lt_or_gt_of_ne ht with h | h
  · have h' : ¬ 0 < lossSum f t := not_lt.mpr h.le
    simp only [h', ↓reduceIte, abs_of_neg h]
    split_ifs with hc
    · have : lossSum f t + f t ≤ 0 := by nlinarith
      rw [abs_of_nonpos this]
      ring
    · have : 0 < lossSum f t + f t := by nlinarith
      rw [abs_of_pos this]
      ring
  · simp only [h, ↓reduceIte, abs_of_pos h]
    split_ifs with hc
    · have : 0 ≤ lossSum f t + f t := by nlinarith
      rw [abs_of_nonneg this]
      ring
    · have : lossSum f t + f t < 0 := by nlinarith
      rw [abs_of_neg this]
      ring

end Cslib.MachineLearning.FollowTheLeaderUnitBall
