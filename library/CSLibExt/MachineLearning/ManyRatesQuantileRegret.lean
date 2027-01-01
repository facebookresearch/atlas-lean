/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import CSLibExt.MachineLearning.PolynomialWeights
import MathlibExt.InformationTheory.LogSum

/-!
# Many learning rates at once: second-order quantile regret

Can one learner satisfy the regret bound of every learning rate of a grid at once, against every
group of experts? For $m \ge 1$ the learner uses a prior law on the experts and a uniform prior on
the rates $1/2, 1/4, \dots, 2^{-m}$. For losses in $[0, 1]$, the regret averaged under the prior
conditioned on any group of positive prior mass satisfies the bound of every grid rate at once.

**Setting.** $K$ is a finite set of experts and $p$ a prior law on $K$; the losses $\ell_t(k)$ of
the rounds $t = 0, 1, \dots$ lie in $[0, 1]$. With $\eta_i = 2^{-(i+1)}$, the learner plays in
round $t$ the weights $w_t(k) = u_t(k) / \sum_j u_t(j)$, where
$u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$, and $R_t(k)$ and
$V_t(k)$ are the sums over the earlier rounds $s < t$ of
$r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and of $r_s(k)^2$. For a law $q$ on $K$ that
vanishes where $p$ does, $\mathrm{KL}(q \Vert p) = \sum_k q(k) \log(q(k)/p(k))$.

* `rate`: the rates $\eta_i = 2^{-(i+1)}$.
* `weight`: the weight $u(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R(k) - \eta_i^2 V(k))$ before
  normalization.
* `state`, `regret`, `sqRegret`: the cumulative regrets $R_t(k)$ and squared regrets $V_t(k)$.
* `strategy`: the weights $w_t(k)$ played in round $t$.
* `learnerLoss`: the learner's total loss $L_T = \sum_{t < T} \sum_k w_t(k) \ell_t(k)$.
* `potential`: $\Phi = \sum_k p(k)\, \frac{1}{m} \sum_{i < m} \exp(\eta_i R(k) - \eta_i^2 V(k))$.
* `strategy_and_regrets`: $R_t(k) = L_t - \sum_{s < t} \ell_s(k)$,
  $V_t(k) = \sum_{s < t} r_s(k)^2$, and for a prior law $p$ and $m \ge 1$ the weights $w_t$ form a
  law.
* `potential_does_not_grow`: for $p \ge 0$ and losses in $[0, 1]$ up to round $T$, the potential
  does not increase from round to round, and $\Phi_T \le \sum_k p(k)$.
* `regret_le_every_rate`: for a prior law $p$, losses in $[0, 1]$, every $i < m$ and every law $q$
  that vanishes where $p$ does, $\sum_k q(k) R_T(k) \le \eta_i \sum_k q(k) V_T(k) + (\mathrm{KL}(q
  \Vert p) + \log m)/\eta_i$; and for a set $S$ with $p(S) > 0$ the same bound holds for the
  averages over $S$ weighted by $p$, with $\log(1/p(S))$ in place of $\mathrm{KL}(q \Vert p)$.
* `regret_le_tuned`: for a prior law $p$, a law $q$ vanishing where $p$ does, losses in $[0, 1]$, $m
  \ge 2$ and $T \le 4^m$, with $A = \mathrm{KL}(q \Vert p) + \log m$ and $\bar V = \sum_k q(k)
  V_T(k)$, $\sum_k q(k) R_T(k) \le \max(\tfrac{5}{2} \sqrt{\bar V A}, 4 A)$.
* `learnerLoss_le_of_zero_losses`: for a prior law $p$, losses in $[0, 1]$ and $m \ge 1$, if
  every expert of a set $S$ with $p(S) > 0$ has loss $0$ in every round before $T$, then
  $L_T \le 4 (\log(1/p(S)) + \log m)$; the same with $\mathrm{KL}(q \Vert p)$ in place of
  $\log(1/p(S))$ for a law $q$ that vanishes where $p$ does and charges only such experts.

**Reading.** For $m \ge 1$, losses in $[0, 1]$ and a set $S$ with $p(S) > 0$, the regret averaged
under $p$ conditioned on $S$ is at most $\eta$ times the same average of the sums of squared
one-round regrets plus $(\log(1/p(S)) + \log m)/\eta$ for every grid rate $\eta$ at once. For $m \ge
2$ and $T \le 4^m$ rounds this gives $\max(\tfrac{5}{2} \sqrt{\bar V A}, 4 A)$ with $A =
\log(1/p(S)) + \log m$ and $\bar V$ the average squared regret over $S$. If $m \ge 1$ and every
expert of $S$ has loss $0$ in every round, the learner's total loss is at most $4 (\log(1/p(S)) +
\log m)$, whatever the number $T$ of rounds. Not claimed: losses outside $[0, 1]$, other laws on the
rates, or lower bounds.

## References

* W. M. Koolen and T. van Erven, *Second-order quantile methods for experts and combinatorial
  games*, Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015.
-/

@[expose] public section

namespace Cslib.MachineLearning.ManyRatesQuantileRegret

open Finset Real

variable {K : Type*} [Fintype K]

/-- **The grid of learning rates.** For a natural number $i$, the rate $\eta_i = 2^{-(i+1)}$, so
that the rates $\eta_0, \eta_1, \eta_2, \dots$ are $1/2, 1/4, 1/8, \dots$

Source: introduced here as notation. -/
noncomputable def rate (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 1)

/-- **Weight of an expert before normalization for real initial weights and the first $m$ grid
rates.** Let $K$ be a finite set of experts, $p : K \to \mathbb{R}$, $m$ a natural number and $R, V
: K \to \mathbb{R}$. With $\eta_i = 2^{-(i+1)}$, the weight of the expert $k$ before normalization
is $$u(k) = p(k) \sum_{i < m} \eta_i \exp\bigl(\eta_i R(k) - \eta_i^2 V(k)\bigr),$$ an empty sum
being $0$.

Source: for a prior law $p$ and $m \ge 1$, these are $m$ times the unnormalized weights obtained by
averaging over the uniform law on the grid in Squint, W. M. Koolen and T. van Erven, *Second-order
quantile methods for experts and combinatorial games*, Proceedings of the 28th Conference on
Learning Theory, PMLR 40, 2015. The formula here also allows real initial weights and an empty
grid. -/
noncomputable def weight (p : K → ℝ) (m : ℕ) (R V : K → ℝ) (k : K) : ℝ :=
  p k * ∑ i ∈ range m, rate i * exp (rate i * R k - rate i ^ 2 * V k)

/-- **Cumulative regrets and squared regrets of the learner.** Let $K$ be a finite set of experts,
$p : K \to \mathbb{R}$, $m$ a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ the
losses of the rounds $0, 1, \dots$. Before round $t$ the learner holds
$R_t, V_t : K \to \mathbb{R}$, with $R_0 = V_0 = 0$, and plays $w_t(k) = u_t(k) / \sum_j u_t(j)$,
read as $0$ when the sum is $0$, where
$u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$. With $r_t(k) = \sum_j w_t(j) \ell_t(j) - \ell_t(k)$, the update is
$R_{t+1}(k) = R_t(k) + r_t(k)$ and $V_{t+1}(k) = V_t(k) + r_t(k)^2$. The value at $t$ is the
pair $(R_t, V_t)$.

Source: for a prior law $p$, $m \ge 1$ and losses in $[0, 1]$, the recursion implements Squint with
a uniform prior on the grid: W. M. Koolen and T. van Erven, *Second-order quantile methods for
experts and combinatorial games*, Proceedings of the 28th Conference on Learning Theory, PMLR
40, 2015. The recursion here also allows arbitrary real inputs and an empty grid. -/
noncomputable def state (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) : ℕ → (K → ℝ) × (K → ℝ)
  | 0 => (0, 0)
  | t + 1 =>
    let R := (state p m ℓ t).1
    let V := (state p m ℓ t).2
    let a := ∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ t j
    (fun k => R k + (a - ℓ t k), fun k => V k + (a - ℓ t k) ^ 2)

/-- **Cumulative regret of the learner against an expert.** Let $K$ be a finite set of experts,
$p : K \to \mathbb{R}$, $m$ a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ the
losses, and let the learner play $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum is
$0$, with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$. The cumulative regret against the expert $k$ before round $t$ is
$R_t(k) = \sum_{s < t} r_s(k)$, where $r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and
$V_t(k) = \sum_{s < t} r_s(k)^2$.

Source: the cumulative regret used by W. M. Koolen and T. van Erven, *Second-order quantile methods
for experts and combinatorial games*, Proceedings of the 28th Conference on Learning Theory, PMLR
40, 2015, written here as the first component of the recursion, also for real initial weights and an
empty grid. -/
noncomputable def regret (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ) (k : K) : ℝ :=
  (state p m ℓ t).1 k

/-- **Cumulative squared regret of the learner against an expert.** Let $K$ be a finite set of
experts, $p : K \to \mathbb{R}$, $m$ a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$
the losses, and let the learner play $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum
is $0$, with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$. The cumulative squared regret against the expert $k$ before round $t$ is
$V_t(k) = \sum_{s < t} r_s(k)^2$, where $r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and
$R_t(k) = \sum_{s < t} r_s(k)$.

Source: the sum of squared one-round regrets used by W. M. Koolen and T. van Erven, *Second-order
quantile methods for experts and combinatorial games*, Proceedings of the 28th Conference on
Learning Theory, PMLR 40, 2015, written here as the second component of the recursion, also for real
initial weights and an empty grid. -/
noncomputable def sqRegret (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ) (k : K) : ℝ :=
  (state p m ℓ t).2 k

/-- **The learner's weights in a round.** Let $K$ be a finite set of experts,
$p : K \to \mathbb{R}$, $m$ a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ the
losses. In round $t$ the learner plays $w_t(k) = u_t(k) / \sum_j u_t(j)$, where
$u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$,
$\eta_i = 2^{-(i+1)}$, and $R_t(k)$, $V_t(k)$ are the sums over the earlier rounds $s < t$ of
$r_s(k)$ and $r_s(k)^2$, with $r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$. When the sum
$\sum_j u_t(j)$ is $0$, for instance when $m = 0$, every weight $w_t(k)$ is $0$.

Source: for a prior law $p$, $m \ge 1$ and losses in $[0, 1]$, Squint with a uniform prior on the
grid: W. M. Koolen and T. van Erven, *Second-order quantile methods for experts and combinatorial
games*, Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015. The zero-denominator
convention and the extension to real initial weights are used here. -/
noncomputable def strategy (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ) (k : K) : ℝ :=
  weight p m (regret p m ℓ t) (sqRegret p m ℓ t) k /
    ∑ j, weight p m (regret p m ℓ t) (sqRegret p m ℓ t) j

/-- **Total loss of the learner.** Let $K$ be a finite set of experts, $p : K \to \mathbb{R}$, $m$
a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ the losses, and let the learner
play in round $t$ the weights $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum is $0$,
with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$,
$\eta_i = 2^{-(i+1)}$ and $R_t(k)$, $V_t(k)$ the cumulative regrets and squared regrets. The total
loss of the first $T$ rounds is $L_T = \sum_{t < T} \sum_k w_t(k) \ell_t(k)$.

Source: for a prior law $p$ and $m \ge 1$, the learner's cumulative loss in the prediction game of
W. M. Koolen and T. van Erven, *Second-order quantile methods for experts and combinatorial games*,
Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015. The formula here also allows
arbitrary real inputs and an empty grid. -/
noncomputable def learnerLoss (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ∑ k, strategy p m ℓ t k * ℓ t k

/-- **The potential of the learner.** For a finite set $K$ of experts, $p : K \to \mathbb{R}$,
a natural number $m$ and $R, V : K \to \mathbb{R}$, with $\eta_i = 2^{-(i+1)}$,
$$\Phi = \sum_{k \in K} p(k)\, \frac{1}{m} \sum_{i < m}
\exp\bigl(\eta_i R(k) - \eta_i^2 V(k)\bigr),$$
read as $0$ when $m = 0$.

Source: for a prior law $p$ and $m \ge 1$, this is the exponential average in the Squint potential
of W. M. Koolen and T. van Erven, *Second-order quantile methods for experts and combinatorial
games*, Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015, with a uniform prior
on the grid and without subtracting $1$. The formula here also allows real initial weights and an
empty grid. -/
noncomputable def potential (p : K → ℝ) (m : ℕ) (R V : K → ℝ) : ℝ :=
  ∑ k, p k * ((∑ i ∈ range m, exp (rate i * R k - rate i ^ 2 * V k)) / m)

/-! ### Elementary facts -/

-- Every rate is positive.
private theorem rate_pos (i : ℕ) : 0 < rate i := by
  unfold rate; positivity

-- Every rate is at most `1/2`.
private theorem rate_le_half (i : ℕ) : rate i ≤ 1 / 2 := by
  unfold rate
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

-- Each rate is twice the next one.
private theorem rate_succ (i : ℕ) : rate i = 2 * rate (i + 1) := by
  unfold rate; rw [pow_succ (1 / 2 : ℝ) (i + 1)]; ring

-- `exp (x - x²) ≤ 1 + x` for `|x| ≤ 1/2`.
private theorem exp_sub_sq_le {x : ℝ} (hx : |x| ≤ 1 / 2) : exp (x - x ^ 2) ≤ 1 + x := by
  have h := PolynomialWeights.le_log_one_minus_of_abs_le_half (y := -x) (by rwa [abs_neg])
  have h1 : 0 < 1 + x := by linarith [neg_abs_le x]
  rw [sub_neg_eq_add, neg_sq, neg_neg, add_comm 1 x] at h
  calc exp (x - x ^ 2) ≤ exp (log (x + 1)) := exp_le_exp.2 (by linarith)
    _ = 1 + x := by rw [exp_log (by linarith)]; ring

omit [Fintype K] in
-- The weights are nonnegative for a nonnegative prior.
private theorem weight_nonneg {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (m : ℕ) (R V : K → ℝ) (k : K) :
    0 ≤ weight p m R V k :=
  mul_nonneg (hp k) (sum_nonneg fun i _ => mul_nonneg (rate_pos i).le (exp_pos _).le)

-- For nonnegative initial weights and losses in `[0, 1]`, the weighted loss lies in `[0, 1]`,
-- including when all played weights are zero.
private theorem avg_mem {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (m : ℕ) (R V ℓ : K → ℝ)
    (hℓ : ∀ k, ℓ k ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j ∧
      ∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j ≤ 1 := by
  have hw := weight_nonneg hp m R V
  have hW : 0 ≤ ∑ i, weight p m R V i := sum_nonneg fun i _ => hw i
  refine ⟨sum_nonneg fun j _ => mul_nonneg (div_nonneg (hw j) hW) (hℓ j).1, ?_⟩
  calc ∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j
      ≤ ∑ j, weight p m R V j / (∑ i, weight p m R V i) :=
        sum_le_sum fun j _ => mul_le_of_le_one_right (div_nonneg (hw j) hW) (hℓ j).2
    _ = (∑ j, weight p m R V j) / (∑ i, weight p m R V i) := by rw [sum_div]
    _ ≤ 1 := div_self_le_one _

-- The weighted regrets of a round add up to `0`.
private theorem sum_weight_mul_regret {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (m : ℕ) (R V ℓ : K → ℝ) :
    ∑ k, weight p m R V k *
      (∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j - ℓ k) = 0 := by
  have hw := weight_nonneg hp m R V
  set W := ∑ i, weight p m R V i with hWdef
  by_cases hW : W = 0
  · have h0 : ∀ k, weight p m R V k = 0 := fun k =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 hW k (mem_univ k)
    simp [h0]
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← hWdef, sum_congr rfl fun j _ => div_mul_eq_mul_div (weight p m R V j) W (ℓ j),
      ← sum_div, mul_div_cancel₀ _ hW]
    simp [mul_comm]

/-! ### The potential -/

-- One round does not raise the potential.
private theorem potential_step {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (m : ℕ) (R V ℓ : K → ℝ)
    (hℓ : ∀ k, ℓ k ∈ Set.Icc (0 : ℝ) 1) :
    potential p m
        (fun k => R k + (∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j - ℓ k))
        (fun k => V k + (∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j - ℓ k) ^ 2) ≤
      potential p m R V := by
  set a := ∑ j, weight p m R V j / (∑ i, weight p m R V i) * ℓ j with ha
  obtain ⟨ha0, ha1⟩ := avg_mem hp m R V ℓ hℓ
  rw [← ha] at ha0 ha1
  -- each exponential grows at most by the factor `1 + η r`
  have hterm : ∀ k, ∀ i ∈ range m,
      exp (rate i * (R k + (a - ℓ k)) - rate i ^ 2 * (V k + (a - ℓ k) ^ 2)) ≤
        exp (rate i * R k - rate i ^ 2 * V k) +
          exp (rate i * R k - rate i ^ 2 * V k) * (rate i * (a - ℓ k)) := by
    intro k i _
    have hr : |rate i * (a - ℓ k)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (rate_pos i)]
      have : |a - ℓ k| ≤ 1 := abs_le.2 ⟨by linarith [(hℓ k).2], by linarith [(hℓ k).1]⟩
      nlinarith [rate_pos i, rate_le_half i, abs_nonneg (a - ℓ k)]
    have h := exp_sub_sq_le hr
    have e : rate i * (R k + (a - ℓ k)) - rate i ^ 2 * (V k + (a - ℓ k) ^ 2) =
        (rate i * R k - rate i ^ 2 * V k) + (rate i * (a - ℓ k) - (rate i * (a - ℓ k)) ^ 2) := by
      ring
    rw [e, exp_add]
    nlinarith [exp_pos (rate i * R k - rate i ^ 2 * V k)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsum : ∀ k, p k * ((∑ i ∈ range m,
      exp (rate i * (R k + (a - ℓ k)) - rate i ^ 2 * (V k + (a - ℓ k) ^ 2))) / m) ≤
      p k * ((∑ i ∈ range m, exp (rate i * R k - rate i ^ 2 * V k)) / m) +
        weight p m R V k * (a - ℓ k) / m := by
    intro k
    have h1 := sum_le_sum (hterm k)
    rw [sum_add_distrib] at h1
    have h2 : p k * ((∑ i ∈ range m,
        exp (rate i * (R k + (a - ℓ k)) - rate i ^ 2 * (V k + (a - ℓ k) ^ 2))) / m) ≤
        p k * ((∑ i ∈ range m, exp (rate i * R k - rate i ^ 2 * V k) +
          ∑ i ∈ range m, exp (rate i * R k - rate i ^ 2 * V k) * (rate i * (a - ℓ k))) / m) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hm) (hp k)
    have h3 : ∑ i ∈ range m, exp (rate i * R k - rate i ^ 2 * V k) * (rate i * (a - ℓ k)) =
        (∑ i ∈ range m, rate i * exp (rate i * R k - rate i ^ 2 * V k)) * (a - ℓ k) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [h3] at h2
    calc _ ≤ _ := h2
      _ = _ := by unfold weight; ring
  have htot := sum_le_sum fun k (_ : k ∈ univ) => hsum k
  rw [sum_add_distrib, ← sum_div, sum_weight_mul_regret hp m R V ℓ, zero_div, add_zero] at htot
  exact htot

/-! ### The learner -/

-- The recursion of the cumulative regrets.
private theorem regret_succ (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ) (k : K) :
    regret p m ℓ (t + 1) k =
      regret p m ℓ t k + (∑ j, strategy p m ℓ t j * ℓ t j - ℓ t k) := rfl

-- The recursion of the cumulative squared regrets.
private theorem sqRegret_succ (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) (t : ℕ) (k : K) :
    sqRegret p m ℓ (t + 1) k =
      sqRegret p m ℓ t k + (∑ j, strategy p m ℓ t j * ℓ t j - ℓ t k) ^ 2 := rfl

/-- **The cumulative regret against an expert is the learner's total loss minus that of the expert,
and for a prior law and $m \ge 1$ the learner's weights form a law.** Let $K$ be a finite set of
experts, $p : K \to \mathbb{R}$, $m$ a natural number and
$\ell_0, \ell_1, \dots : K \to \mathbb{R}$ losses. Before round $t$ the learner holds
$R_t, V_t : K \to \mathbb{R}$, with $R_0 = V_0 = 0$, and plays
$w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum is $0$, with
$u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$; with $r_t(k) = \sum_j w_t(j) \ell_t(j) - \ell_t(k)$ it updates
$R_{t+1}(k) = R_t(k) + r_t(k)$ and $V_{t+1}(k) = V_t(k) + r_t(k)^2$. Let
$L_t = \sum_{s < t} \sum_j w_s(j) \ell_s(j)$ be the learner's total loss. Then:

1. for every $t$ and every expert $k$, $R_t(k) = L_t - \sum_{s < t} \ell_s(k)$;
2. for every $t$ and every expert $k$, $V_t(k) = \sum_{s < t} r_s(k)^2$;
3. if $p(k) \ge 0$ for every $k$, $\sum_k p(k) = 1$ and $m \ge 1$, then for every $t$ the weights
   satisfy $w_t(k) \ge 0$ and $\sum_k w_t(k) = 1$.

Source: for a prior law, $m \ge 1$ and losses in $[0, 1]$, items 1 and 2 are the definitions of
cumulative regret and cumulative squared regret, and item 3 is the normalization of the Squint
strategy, in W. M. Koolen and T. van Erven, *Second-order quantile methods for experts and
combinatorial games*, Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015. Derived
here: items 1 and 2 for arbitrary real weights, possibly no rates and arbitrary real losses, and
item 3 for arbitrary real losses. -/
theorem strategy_and_regrets (p : K → ℝ) (m : ℕ) (ℓ : ℕ → K → ℝ) :
    (∀ t k, regret p m ℓ t k = learnerLoss p m ℓ t - ∑ s ∈ range t, ℓ s k) ∧
    (∀ t k, sqRegret p m ℓ t k =
      ∑ s ∈ range t, (∑ j, strategy p m ℓ s j * ℓ s j - ℓ s k) ^ 2) ∧
    ((∀ k, 0 ≤ p k) → ∑ k, p k = 1 → 1 ≤ m →
      ∀ t, (∀ k, 0 ≤ strategy p m ℓ t k) ∧ ∑ k, strategy p m ℓ t k = 1) := by
  refine ⟨fun t k => ?_, fun t k => ?_, fun hp0 hp1 hm t => ?_⟩
  · induction t with
    | zero => simp [regret, state, learnerLoss]
    | succ t ih =>
      rw [regret_succ, ih, learnerLoss, learnerLoss, sum_range_succ, sum_range_succ]
      ring
  · induction t with
    | zero => simp [sqRegret, state]
    | succ t ih => rw [sqRegret_succ, ih, sum_range_succ]
  · have hw := weight_nonneg hp0 m (regret p m ℓ t) (sqRegret p m ℓ t)
    obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < p k := by
      by_contra h
      push Not at h
      have : ∑ k, p k = 0 := sum_eq_zero fun k _ => le_antisymm (h k) (hp0 k)
      linarith
    have hin : 0 < ∑ i ∈ range m, rate i *
        exp (rate i * regret p m ℓ t k₀ - rate i ^ 2 * sqRegret p m ℓ t k₀) :=
      sum_pos (fun i _ => mul_pos (rate_pos i) (exp_pos _)) ⟨0, mem_range.2 hm⟩
    have hW : 0 < ∑ j, weight p m (regret p m ℓ t) (sqRegret p m ℓ t) j :=
      lt_of_lt_of_le (mul_pos hk₀ hin)
        (single_le_sum (fun j _ => hw j) (mem_univ k₀))
    refine ⟨fun k => div_nonneg (hw k) hW.le, ?_⟩
    simp only [strategy]
    rw [← sum_div, div_self hW.ne']

/-- **For a nonnegative prior on the experts and losses in $[0, 1]$, the potential of the learner
does not increase from round to round and stays at most the total prior weight.** Let $K$ be a
finite set of experts, $p : K \to \mathbb{R}$ with $p(k) \ge 0$ for every $k$, $m$ a natural number
and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ losses with $\ell_t(k) \in [0, 1]$ for every $t < T$
and every $k$. Let the learner play $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum is
$0$, with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$, where $R_t(k)$ and $V_t(k)$ are the sums over $s < t$ of
$r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and of $r_s(k)^2$. Let
$$\Phi_t = \sum_k p(k)\, \frac{1}{m} \sum_{i < m}
\exp\bigl(\eta_i R_t(k) - \eta_i^2 V_t(k)\bigr),$$
read as $0$ when $m = 0$. Then:

1. $\Phi_{t+1} \le \Phi_t$ for every $t < T$;
2. $\Phi_T \le \sum_k p(k)$.

Source: for a prior law on the experts and $m \ge 1$, the two conclusions follow from the Squint
potential argument with a uniform prior on the grid: W. M. Koolen and T. van Erven, *Second-order
quantile methods for experts and combinatorial games*, Proceedings of the 28th Conference on
Learning Theory, PMLR 40, 2015. Derived here: the extension to arbitrary nonnegative initial weights
and to $m = 0$. -/
theorem potential_does_not_grow {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (m : ℕ) {ℓ : ℕ → K → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t < T, potential p m (regret p m ℓ (t + 1)) (sqRegret p m ℓ (t + 1)) ≤
      potential p m (regret p m ℓ t) (sqRegret p m ℓ t)) ∧
    potential p m (regret p m ℓ T) (sqRegret p m ℓ T) ≤ ∑ k, p k := by
  have hstep : ∀ t < T, potential p m (regret p m ℓ (t + 1)) (sqRegret p m ℓ (t + 1)) ≤
      potential p m (regret p m ℓ t) (sqRegret p m ℓ t) := fun t ht =>
    potential_step hp m (regret p m ℓ t) (sqRegret p m ℓ t) (ℓ t) (hℓ t ht)
  refine ⟨hstep, ?_⟩
  have hdown : ∀ t ≤ T, potential p m (regret p m ℓ t) (sqRegret p m ℓ t) ≤
      potential p m (regret p m ℓ 0) (sqRegret p m ℓ 0) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih => intro ht; exact (hstep t (by omega)).trans (ih (by omega))
  refine (hdown T le_rfl).trans ?_
  have h0 : potential p m (regret p m ℓ 0) (sqRegret p m ℓ 0) = ∑ k, p k * ((m : ℝ) / m) := by
    simp [potential, regret, sqRegret, state]
  rw [h0]
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (hp k) (div_self_le_one _)

/-! ### Regret bounds -/

-- Gibbs' inequality in the form needed here, from the log-sum inequality on the experts of
-- positive prior weight: `∑ q log X ≤ ∑ q log (q / p)` when `∑ p X ≤ 1`.
private theorem sum_mul_log_le {p q X : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k)
    (hq1 : ∑ k, q k = 1) (hqp : ∀ k, p k = 0 → q k = 0) (hX : ∀ k, 0 < X k)
    (hpX : ∑ k, p k * X k ≤ 1) :
    ∑ k, q k * log (X k) ≤ ∑ k, q k * log (q k / p k) := by
  classical
  set s := univ.filter fun k => 0 < p k with hs
  have hmem : ∀ k, k ∈ s ↔ 0 < p k := fun k => by simp [hs]
  have hoff : ∀ k ∈ univ, k ∉ s → q k = 0 := fun k _ hk =>
    hqp k (le_antisymm (not_lt.1 fun h => hk ((hmem k).2 h)) (hp0 k))
  have hls := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div s q (fun k => p k * X k)
    (fun k _ => hq0 k) (fun k hk => mul_pos ((hmem k).1 hk) (hX k))
  have hqs : ∑ k ∈ s, q k = 1 := by rw [← hq1]; exact sum_subset (subset_univ s) hoff
  have hpXs : ∑ k ∈ s, p k * X k ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun k _ _ => mul_nonneg (hp0 k) (hX k).le).trans hpX
  have hsne : s.Nonempty := nonempty_of_sum_ne_zero (by rw [hqs]; exact one_ne_zero)
  have hpXpos : 0 < ∑ k ∈ s, p k * X k :=
    sum_pos (fun k hk => mul_pos ((hmem k).1 hk) (hX k)) hsne
  have hlog0 : 0 ≤ log (1 / ∑ k ∈ s, p k * X k) :=
    log_nonneg (by rw [le_div_iff₀ hpXpos, one_mul]; exact hpXs)
  rw [hqs, one_mul] at hls
  have hterm : ∀ k ∈ s, q k * log (q k / (p k * X k)) =
      q k * log (q k / p k) - q k * log (X k) := by
    intro k hk
    rcases (hq0 k).eq_or_lt with h | h
    · rw [← h]; ring
    · have hpk := (hmem k).1 hk
      rw [log_div h.ne' (mul_pos hpk (hX k)).ne', log_mul hpk.ne' (hX k).ne',
        log_div h.ne' hpk.ne']
      ring
  rw [sum_congr rfl hterm, sum_sub_distrib] at hls
  have e1 : ∑ k ∈ s, q k * log (q k / p k) = ∑ k, q k * log (q k / p k) :=
    sum_subset (subset_univ s) fun k hk hks => by rw [hoff k hk hks, zero_mul]
  have e2 : ∑ k ∈ s, q k * log (X k) = ∑ k, q k * log (X k) :=
    sum_subset (subset_univ s) fun k hk hks => by rw [hoff k hk hks, zero_mul]
  rw [e1, e2] at hls
  linarith

open Classical in
-- The conditional law of `p` on a set `S` of positive mass.
private theorem cond_facts {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (S : Finset K)
    (hS : 0 < ∑ k ∈ S, p k) (f : K → ℝ) :
    let q : K → ℝ := fun k => if k ∈ S then p k / ∑ j ∈ S, p j else 0
    (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ (∀ k, p k = 0 → q k = 0) ∧
      ∑ k, q k * f k = (∑ k ∈ S, p k * f k) / ∑ k ∈ S, p k ∧
      ∑ k, q k * log (q k / p k) = log (1 / ∑ k ∈ S, p k) := by
  intro q
  set P := ∑ j ∈ S, p j with hP
  have hsumS : ∀ g : K → ℝ, ∑ k, (if k ∈ S then g k else 0) = ∑ k ∈ S, g k := fun g => by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  refine ⟨fun k => ?_, ?_, fun k hk => ?_, ?_, ?_⟩
  · simp only [q]; split_ifs
    · exact div_nonneg (hp0 k) hS.le
    · exact le_rfl
  · simp only [q]; rw [hsumS (fun k => p k / P), ← sum_div, div_self hS.ne']
  · simp only [q, hk, zero_div, ite_self]
  · simp only [q, ite_mul, zero_mul]
    rw [hsumS (fun k => p k / P * f k), sum_div]
    exact sum_congr rfl fun k _ => by ring
  · have hterm : ∀ k, q k * log (q k / p k) =
        if k ∈ S then p k / P * log (1 / P) else 0 := by
      intro k
      by_cases hk : k ∈ S
      · simp only [q, hk, ↓reduceIte]
        rcases (hp0 k).eq_or_lt with h | h
        · rw [← h]; simp
        · congr 2; field_simp; exact div_self hS.ne'
      · simp [q, hk]
    simp only [hterm]
    rw [hsumS (fun k => p k / P * log (1 / P)), ← sum_mul, ← sum_div, div_self hS.ne', one_mul]

-- The bound at one rate for a law `q` supported on the positive entries of `p`.
private theorem regret_le_rate {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) {m : ℕ}
    {ℓ : ℕ → K → ℝ} {T : ℕ} (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i < m)
    {q : K → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) (hqp : ∀ k, p k = 0 → q k = 0) :
    ∑ k, q k * regret p m ℓ T k ≤
      rate i * ∑ k, q k * sqRegret p m ℓ T k +
        (∑ k, q k * log (q k / p k) + log m) / rate i := by
  set R := regret p m ℓ T
  set V := sqRegret p m ℓ T
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set X : K → ℝ := fun k => (∑ j ∈ range m, exp (rate j * R k - rate j ^ 2 * V k)) / m with hX
  have hXpos : ∀ k, 0 < X k := fun k =>
    div_pos (sum_pos (fun j _ => exp_pos _) ⟨0, mem_range.2 (by omega)⟩) hm
  have hpot : ∑ k, p k * X k ≤ 1 := by
    have := (potential_does_not_grow hp0 m hℓ).2
    rw [hp1] at this
    exact this
  have hg := sum_mul_log_le hp0 hq0 hq1 hqp hXpos hpot
  -- `log X k ≥ η R k - η² V k - log m`
  have hlogX : ∀ k, rate i * R k - rate i ^ 2 * V k - log m ≤ log (X k) := by
    intro k
    have hle : exp (rate i * R k - rate i ^ 2 * V k) / m ≤ X k :=
      div_le_div_of_nonneg_right
        (single_le_sum (f := fun j => exp (rate j * R k - rate j ^ 2 * V k))
          (fun j _ => (exp_pos _).le) (mem_range.2 hi)) hm.le
    have := log_le_log (div_pos (exp_pos _) hm) hle
    rwa [log_div (exp_pos _).ne' hm.ne', log_exp] at this
  have hsum : ∑ k, q k * (rate i * R k - rate i ^ 2 * V k - log m) ≤ ∑ k, q k * log (X k) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlogX k) (hq0 k)
  have hexp : ∑ k, q k * (rate i * R k - rate i ^ 2 * V k - log m) =
      rate i * ∑ k, q k * R k - rate i ^ 2 * ∑ k, q k * V k - log m := by
    simp only [mul_sub, sum_sub_distrib, mul_sum, ← sum_mul, hq1]
    rw [one_mul]
    congr 1; congr 1
    · exact sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun k _ => by ring
  have hη := rate_pos i
  have key : rate i * ∑ k, q k * R k ≤
      rate i * (rate i * ∑ k, q k * V k + (∑ k, q k * log (q k / p k) + log m) / rate i) := by
    rw [mul_add, mul_div_cancel₀ _ hη.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hη

/-- **For a prior law on the experts and losses in $[0, 1]$, the regret against every law $q$ that
vanishes where the prior does is at most $\eta$ times the squared regret plus
$(\mathrm{KL}(q \Vert p) + \log m)/\eta$, for every rate $\eta$ of the grid at once.** Let $K$ be a
finite set of experts, $p : K \to \mathbb{R}$ a prior law ($p(k) \ge 0$, $\sum_k p(k) = 1$), $m$ a
natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ losses with $\ell_t(k) \in [0, 1]$ for
every $t < T$ and every $k$. Let the learner play $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$
when the sum is $0$, with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$
and $\eta_i = 2^{-(i+1)}$, where $R_t(k)$ and $V_t(k)$ are the sums over $s < t$ of
$r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and of $r_s(k)^2$. Write $R = R_T$, $V = V_T$, $\log$
for the natural logarithm and, for a law $q$ on $K$ with $q(k) = 0$ wherever $p(k) = 0$,
$\mathrm{KL}(q \Vert p) = \sum_k q(k) \log(q(k)/p(k))$, a term with $q(k) = 0$ being $0$. Then for
every $i < m$:

1. for every law $q$ on $K$ ($q(k) \ge 0$, $\sum_k q(k) = 1$) with $q(k) = 0$ wherever $p(k) = 0$,
   $$\sum_k q(k) R(k) \le \eta_i \sum_k q(k) V(k) +
   \frac{\mathrm{KL}(q \Vert p) + \log m}{\eta_i};$$
2. for every set $S$ of experts with prior mass $p(S) = \sum_{k \in S} p(k) > 0$,
   $$\frac{1}{p(S)} \sum_{k \in S} p(k) R(k) \le \frac{\eta_i}{p(S)} \sum_{k \in S} p(k) V(k) +
   \frac{\log(1/p(S)) + \log m}{\eta_i}.$$

Source: the Squint potential bound of W. M. Koolen and T. van Erven, *Second-order quantile methods
for experts and combinatorial games*, Proceedings of the 28th Conference on Learning Theory, PMLR
40, 2015, in the form for a rate of positive prior mass. Here every grid rate has prior mass $1/m$;
the log-sum inequality gives item 1 for a comparison law $q$, and conditioning $p$ on $S$ gives
item 2. -/
theorem regret_le_every_rate {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) {m : ℕ}
    {ℓ : ℕ → K → ℝ} {T : ℕ} (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) {i : ℕ}
    (hi : i < m) :
    (∀ q : K → ℝ, (∀ k, 0 ≤ q k) → ∑ k, q k = 1 → (∀ k, p k = 0 → q k = 0) →
      ∑ k, q k * regret p m ℓ T k ≤
        rate i * ∑ k, q k * sqRegret p m ℓ T k +
          (∑ k, q k * log (q k / p k) + log m) / rate i) ∧
    (∀ S : Finset K, 0 < ∑ k ∈ S, p k →
      (∑ k ∈ S, p k * regret p m ℓ T k) / ∑ k ∈ S, p k ≤
        rate i * ((∑ k ∈ S, p k * sqRegret p m ℓ T k) / ∑ k ∈ S, p k) +
          (log (1 / ∑ k ∈ S, p k) + log m) / rate i) := by
  refine ⟨fun q hq0 hq1 hqp => regret_le_rate hp0 hp1 hℓ hi hq0 hq1 hqp, fun S hS => ?_⟩
  classical
  obtain ⟨hq0, hq1, hqp, -, -⟩ := cond_facts hp0 S hS (regret p m ℓ T)
  have h := regret_le_rate hp0 hp1 hℓ hi hq0 hq1 hqp
  rwa [(cond_facts hp0 S hS (regret p m ℓ T)).2.2.2.1,
    (cond_facts hp0 S hS (sqRegret p m ℓ T)).2.2.2.1,
    (cond_facts hp0 S hS (regret p m ℓ T)).2.2.2.2] at h

-- The cumulative squared regret lies between `0` and the number of rounds.
private theorem sqRegret_mem {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (m : ℕ) {ℓ : ℕ → K → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) (k : K) :
    0 ≤ sqRegret p m ℓ T k ∧ sqRegret p m ℓ T k ≤ T := by
  have hV := (strategy_and_regrets p m ℓ).2.1 T k
  rw [hV]
  refine ⟨sum_nonneg fun s _ => sq_nonneg _, ?_⟩
  calc ∑ s ∈ range T, (∑ j, strategy p m ℓ s j * ℓ s j - ℓ s k) ^ 2
      ≤ ∑ _s ∈ range T, (1 : ℝ) := sum_le_sum fun s hs => by
        obtain ⟨ha0, ha1⟩ := avg_mem hp0 m (regret p m ℓ s) (sqRegret p m ℓ s) (ℓ s)
          (hℓ s (mem_range.1 hs))
        have h0 := (hℓ s (mem_range.1 hs) k).1
        have h1 := (hℓ s (mem_range.1 hs) k).2
        change (∑ j, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) j /
          (∑ i, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) i) * ℓ s j - ℓ s k) ^ 2 ≤ 1
        nlinarith
    _ = T := by simp

-- From the bound at every rate of the grid to the tuned bound.
private theorem tuned_of_grid {G V A : ℝ} {m : ℕ} (hm : 2 ≤ m) (hV0 : 0 ≤ V)
    (hVm : V ≤ 4 ^ m) (hA : 1 / 4 ≤ A) (h : ∀ i < m, G ≤ rate i * V + A / rate i) :
    G ≤ max (5 / 2 * √(V * A)) (4 * A) := by
  by_cases hcase : V ≤ 4 * A
  · have h0 := h 0 (by omega)
    have hr : rate 0 = 1 / 2 := by norm_num [rate]
    rw [hr] at h0
    exact le_max_of_le_right (by linarith)
  push Not at hcase
  have hApos : 0 < A := by linarith
  have hVpos : 0 < V := by linarith
  set s := √(V * A) with hs
  have hspos : 0 < s := sqrt_pos.2 (mul_pos hVpos hApos)
  have hs2 : s ^ 2 = V * A := sq_sqrt (mul_pos hVpos hApos).le
  set x := s / V with hx
  have hxpos : 0 < x := div_pos hspos hVpos
  have hsx : s = x * V := by rw [hx, div_mul_cancel₀ _ hVpos.ne']
  have hAx : A = x ^ 2 * V := by
    have : x ^ 2 * V * V = A * V := by rw [mul_assoc, ← sq, ← mul_pow, ← hsx, hs2]; ring
    exact (mul_right_cancel₀ hVpos.ne' this).symm
  have hxhalf : x < 1 / 2 := by
    have : (2 * s) ^ 2 < V ^ 2 := by nlinarith
    have h2 : 2 * s < V :=
      (pow_lt_pow_iff_left₀ (by positivity) hVpos.le two_ne_zero).1 this
    rw [hx, div_lt_iff₀ hVpos]; linarith
  -- a rate within a factor `2` of `x` gives `5/2 s`
  have hkey : ∀ η, x / 2 ≤ η → η ≤ 2 * x → η * V + A / η ≤ 5 / 2 * s := by
    intro η h1 h2
    have hη : 0 < η := by linarith
    have e : η * V + A / η = 5 / 2 * s + V * ((η - x / 2) * (η - 2 * x)) / η := by
      rw [hAx, hsx]; field_simp; ring
    rw [e]
    have : V * ((η - x / 2) * (η - 2 * x)) / η ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hVpos.le
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) hη.le
    linarith
  -- the first rate at most `x` in the infinite sequence, possibly beyond the grid
  classical
  have hex : ∃ i, rate i ≤ x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxpos (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, le_trans ?_ hn.le⟩
    unfold rate; rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  set i₀ := Nat.find hex with hi₀
  have hle : rate i₀ ≤ x := Nat.find_spec hex
  have hmin : ∀ j < i₀, x < rate j := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hi0 : i₀ ≠ 0 := by
    intro h0
    rw [h0] at hle
    norm_num [rate] at hle
    linarith
  obtain ⟨j, hj⟩ : ∃ j, i₀ = j + 1 := ⟨i₀ - 1, by omega⟩
  have hlow : x / 2 ≤ rate i₀ := by
    have h1 := hmin j (by omega)
    rw [rate_succ j] at h1
    rw [hj]
    linarith
  by_cases hi : i₀ < m
  · exact (h i₀ hi).trans ((hkey _ hlow (by linarith)).trans (le_max_left _ _))
  · push Not at hi
    have hlt : m - 1 < m := by omega
    have hgt : x < rate (m - 1) := hmin (m - 1) (by omega)
    have hup : rate (m - 1) ≤ 2 * x := by
      have hr : rate (m - 1) = (1 / 2 : ℝ) ^ m := by
        unfold rate; rw [Nat.sub_add_cancel (by omega)]
      rw [hr]
      have hsq : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ (2 * x) ^ 2 := by
        have e1 : ((1 / 2 : ℝ) ^ m) ^ 2 = 1 / 4 ^ m := by
          rw [← pow_mul, mul_comm, pow_mul, one_div, one_div, ← inv_pow]; norm_num
        have e2 : (2 * x) ^ 2 = 4 * A / V := by
          rw [hAx]; field_simp; ring
        rw [e1, e2, div_le_div_iff₀ (by positivity) hVpos]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 hsq
    exact (h _ hlt).trans ((hkey _ (by linarith) hup).trans (le_max_left _ _))

/-- **For a prior law on the experts, losses in $[0, 1]$, $m \ge 2$ rates and $T \le 4^m$ rounds,
the regret against every law $q$ that vanishes where the prior does is at most
$\max(\tfrac{5}{2} \sqrt{\bar V A}, 4 A)$, with $A = \mathrm{KL}(q \Vert p) + \log m$ and $\bar V$
the squared regret averaged by $q$.** Let $K$ be a finite set of experts, $p : K \to \mathbb{R}$ a
prior law ($p(k) \ge 0$, $\sum_k p(k) = 1$), $m \ge 2$ a natural number, $T \le 4^m$ a natural
number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ losses with $\ell_t(k) \in [0, 1]$ for every
$t < T$ and every $k$. Let the learner play $w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the
sum is $0$, with $u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and
$\eta_i = 2^{-(i+1)}$, where $R_t(k)$ and $V_t(k)$ are the sums over $s < t$ of
$r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and of $r_s(k)^2$. Write $R = R_T$, $V = V_T$, $\log$
for the natural logarithm and, for a law $q$ on $K$ with $q(k) = 0$ wherever $p(k) = 0$,
$\mathrm{KL}(q \Vert p) = \sum_k q(k) \log(q(k)/p(k))$, a term with $q(k) = 0$ being $0$. Then:

1. for every law $q$ on $K$ ($q(k) \ge 0$, $\sum_k q(k) = 1$) with $q(k) = 0$ wherever $p(k) = 0$,
   with $A = \mathrm{KL}(q \Vert p) + \log m$ and $\bar V = \sum_k q(k) V(k)$,
   $$\sum_k q(k) R(k) \le \max\Bigl(\tfrac{5}{2} \sqrt{\bar V A},\ 4 A\Bigr);$$
2. for every set $S$ of experts with prior mass $p(S) = \sum_{k \in S} p(k) > 0$, with
   $A = \log(1/p(S)) + \log m$ and $\bar V = \frac{1}{p(S)} \sum_{k \in S} p(k) V(k)$,
   $$\frac{1}{p(S)} \sum_{k \in S} p(k) R(k) \le \max\Bigl(\tfrac{5}{2} \sqrt{\bar V A},\
   4 A\Bigr).$$

Source: second-order quantile bounds for Squint with suitable priors on the learning rate: W. M.
Koolen and T. van Erven, *Second-order quantile methods for experts and combinatorial games*,
Proceedings of the 28th Conference on Learning Theory, PMLR 40, 2015. Derived here: the estimate
with constants $5/2$ and $4$ for the stated finite uniform grid and $T \le 4^m$. -/
theorem regret_le_tuned {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) {m : ℕ}
    (hm : 2 ≤ m) {ℓ : ℕ → K → ℝ} {T : ℕ} (hT : T ≤ 4 ^ m)
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) :
    (∀ q : K → ℝ, (∀ k, 0 ≤ q k) → ∑ k, q k = 1 → (∀ k, p k = 0 → q k = 0) →
      ∑ k, q k * regret p m ℓ T k ≤
        max (5 / 2 * √((∑ k, q k * sqRegret p m ℓ T k) *
            (∑ k, q k * log (q k / p k) + log m)))
          (4 * (∑ k, q k * log (q k / p k) + log m))) ∧
    (∀ S : Finset K, 0 < ∑ k ∈ S, p k →
      (∑ k ∈ S, p k * regret p m ℓ T k) / ∑ k ∈ S, p k ≤
        max (5 / 2 * √((∑ k ∈ S, p k * sqRegret p m ℓ T k) / (∑ k ∈ S, p k) *
            (log (1 / ∑ k ∈ S, p k) + log m)))
          (4 * (log (1 / ∑ k ∈ S, p k) + log m))) := by
  have hq : ∀ q : K → ℝ, (∀ k, 0 ≤ q k) → ∑ k, q k = 1 → (∀ k, p k = 0 → q k = 0) →
      ∑ k, q k * regret p m ℓ T k ≤
        max (5 / 2 * √((∑ k, q k * sqRegret p m ℓ T k) *
            (∑ k, q k * log (q k / p k) + log m)))
          (4 * (∑ k, q k * log (q k / p k) + log m)) := by
    intro q hq0 hq1 hqp
    have hV0 : 0 ≤ ∑ k, q k * sqRegret p m ℓ T k :=
      sum_nonneg fun k _ => mul_nonneg (hq0 k) (sqRegret_mem hp0 m hℓ k).1
    have hVm : ∑ k, q k * sqRegret p m ℓ T k ≤ 4 ^ m := by
      calc ∑ k, q k * sqRegret p m ℓ T k ≤ ∑ k, q k * T :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sqRegret_mem hp0 m hℓ k).2 (hq0 k)
        _ = T := by rw [← sum_mul, hq1, one_mul]
        _ ≤ 4 ^ m := by exact_mod_cast hT
    have hA : 1 / 4 ≤ ∑ k, q k * log (q k / p k) + log m := by
      have h1 : 0 ≤ ∑ k, q k * log (q k / p k) := by
        simpa using sum_mul_log_le hp0 hq0 hq1 hqp (X := fun _ => 1) (fun _ => one_pos)
          (by simp [hp1])
      have h2 : log 2 ≤ log m := log_le_log (by norm_num) (by exact_mod_cast hm)
      have h3 : 1 - (2 : ℝ)⁻¹ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
      linarith
    exact tuned_of_grid hm hV0 hVm hA fun i hi => regret_le_rate hp0 hp1 hℓ hi hq0 hq1 hqp
  refine ⟨hq, fun S hS => ?_⟩
  classical
  obtain ⟨hq0, hq1, hqp, -, -⟩ := cond_facts hp0 S hS (regret p m ℓ T)
  have h := hq _ hq0 hq1 hqp
  rwa [(cond_facts hp0 S hS (regret p m ℓ T)).2.2.2.1,
    (cond_facts hp0 S hS (sqRegret p m ℓ T)).2.2.2.1,
    (cond_facts hp0 S hS (regret p m ℓ T)).2.2.2.2] at h

/-- **For a prior law on the experts, losses in $[0, 1]$ and $m \ge 1$ rates, if every expert
charged by a law $q$ that vanishes where the prior does has loss $0$ in every round, the learner's
total loss is at most $4 (\mathrm{KL}(q \Vert p) + \log m)$, whatever the number of rounds.** Let
$K$ be a finite set of experts, $p : K \to \mathbb{R}$ a prior law ($p(k) \ge 0$,
$\sum_k p(k) = 1$), $m \ge 1$ a natural number and $\ell_0, \ell_1, \dots : K \to \mathbb{R}$ losses
with $\ell_t(k) \in [0, 1]$ for every $t < T$ and every $k$. Let the learner play
$w_t(k) = u_t(k) / \sum_j u_t(j)$, read as $0$ when the sum is $0$, with
$u_t(k) = p(k) \sum_{i < m} \eta_i \exp(\eta_i R_t(k) - \eta_i^2 V_t(k))$ and $\eta_i = 2^{-(i+1)}$,
where $R_t(k)$ and $V_t(k)$ are the sums over $s < t$ of
$r_s(k) = \sum_j w_s(j) \ell_s(j) - \ell_s(k)$ and of $r_s(k)^2$. Let
$L_T = \sum_{t < T} \sum_k w_t(k) \ell_t(k)$ be the learner's total loss, $\log$ the natural
logarithm and, for a law $q$ on $K$ with $q(k) = 0$ wherever $p(k) = 0$,
$\mathrm{KL}(q \Vert p) = \sum_k q(k) \log(q(k)/p(k))$, a term with $q(k) = 0$ being $0$. Then:

1. for every law $q$ on $K$ ($q(k) \ge 0$, $\sum_k q(k) = 1$) with $q(k) = 0$ wherever $p(k) = 0$,
   such that every expert $k$ with $q(k) > 0$ has $\ell_t(k) = 0$ for every $t < T$,
   $$L_T \le 4 \bigl(\mathrm{KL}(q \Vert p) + \log m\bigr);$$
2. for every set $S$ of experts with prior mass $p(S) = \sum_{k \in S} p(k) > 0$ such that every
   expert of $S$ has $\ell_t(k) = 0$ for every $t < T$,
   $$L_T \le 4 \bigl(\log(1/p(S)) + \log m\bigr).$$

Source: derived here from the Squint bound at rate $1/2$ by bounding the sum of squared regrets
against a zero-loss expert by the learner's loss. The potential argument is due to W. M. Koolen and
T. van Erven, *Second-order quantile methods for experts and combinatorial games*, Proceedings of
the 28th Conference on Learning Theory, PMLR 40, 2015. -/
theorem learnerLoss_le_of_zero_losses {p : K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    {m : ℕ} (hm : 1 ≤ m) {ℓ : ℕ → K → ℝ} {T : ℕ}
    (hℓ : ∀ t < T, ∀ k, ℓ t k ∈ Set.Icc (0 : ℝ) 1) :
    (∀ q : K → ℝ, (∀ k, 0 ≤ q k) → ∑ k, q k = 1 → (∀ k, p k = 0 → q k = 0) →
      (∀ k, 0 < q k → ∀ t < T, ℓ t k = 0) →
      learnerLoss p m ℓ T ≤ 4 * (∑ k, q k * log (q k / p k) + log m)) ∧
    (∀ S : Finset K, 0 < ∑ k ∈ S, p k → (∀ k ∈ S, ∀ t < T, ℓ t k = 0) →
      learnerLoss p m ℓ T ≤ 4 * (log (1 / ∑ k ∈ S, p k) + log m)) := by
  have hq : ∀ q : K → ℝ, (∀ k, 0 ≤ q k) → ∑ k, q k = 1 → (∀ k, p k = 0 → q k = 0) →
      (∀ k, 0 < q k → ∀ t < T, ℓ t k = 0) →
      learnerLoss p m ℓ T ≤ 4 * (∑ k, q k * log (q k / p k) + log m) := by
    intro q hq0 hq1 hqp hz
    have h := regret_le_rate hp0 hp1 hℓ (show 0 < m by omega) hq0 hq1 hqp
    have hr : rate 0 = 1 / 2 := by norm_num [rate]
    rw [hr] at h
    -- on the experts that never lose, the regret is the learner's loss, above the squared regret
    have hRV : ∀ k, 0 < q k →
        regret p m ℓ T k = learnerLoss p m ℓ T ∧ sqRegret p m ℓ T k ≤ learnerLoss p m ℓ T := by
      intro k hk
      have hR := (strategy_and_regrets p m ℓ).1 T k
      have hzero : ∑ s ∈ range T, ℓ s k = 0 :=
        sum_eq_zero fun s hs => hz k hk s (mem_range.1 hs)
      rw [hzero, sub_zero] at hR
      refine ⟨hR, ?_⟩
      rw [(strategy_and_regrets p m ℓ).2.1 T k, learnerLoss]
      refine sum_le_sum fun s hs => ?_
      obtain ⟨ha0, ha1⟩ := avg_mem hp0 m (regret p m ℓ s) (sqRegret p m ℓ s) (ℓ s)
        (hℓ s (mem_range.1 hs))
      rw [hz k hk s (mem_range.1 hs), sub_zero]
      change (∑ j, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) j /
          (∑ i, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) i) * ℓ s j) ^ 2 ≤
        ∑ j, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) j /
          (∑ i, weight p m (regret p m ℓ s) (sqRegret p m ℓ s) i) * ℓ s j
      nlinarith
    have hG : ∑ k, q k * regret p m ℓ T k = learnerLoss p m ℓ T := by
      have : ∀ k, q k * regret p m ℓ T k = q k * learnerLoss p m ℓ T := fun k => by
        rcases (hq0 k).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · rw [(hRV k h0).1]
      rw [sum_congr rfl fun k _ => this k, ← sum_mul, hq1, one_mul]
    have hV : ∑ k, q k * sqRegret p m ℓ T k ≤ learnerLoss p m ℓ T := by
      calc ∑ k, q k * sqRegret p m ℓ T k ≤ ∑ k, q k * learnerLoss p m ℓ T :=
            sum_le_sum fun k _ => by
              rcases (hq0 k).eq_or_lt with h0 | h0
              · rw [← h0, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (hRV k h0).2 h0.le
        _ = learnerLoss p m ℓ T := by rw [← sum_mul, hq1, one_mul]
    rw [hG] at h
    have h2 : (∑ k, q k * log (q k / p k) + log m) / (1 / 2) =
        2 * (∑ k, q k * log (q k / p k) + log m) := by ring
    rw [h2] at h
    linarith
  refine ⟨hq, fun S hS hzS => ?_⟩
  classical
  obtain ⟨hq0, hq1, hqp, -, hkl⟩ := cond_facts hp0 S hS (regret p m ℓ T)
  have h := hq _ hq0 hq1 hqp (fun k hk t ht => by
    by_cases hkS : k ∈ S
    · exact hzS k hkS t ht
    · simp [hkS] at hk)
  rwa [hkl] at h

end Cslib.MachineLearning.ManyRatesQuantileRegret
