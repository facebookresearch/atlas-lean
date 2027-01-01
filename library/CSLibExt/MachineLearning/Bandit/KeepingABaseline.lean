/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exploring while keeping a fraction of a known baseline

A system in use has a known mean reward `μ₀` per round. A bandit algorithm should explore, but
at every time the total reward must stay at least a fraction `1 - α` of what the system in use
would have given. The algorithm's `j`-th action has mean reward `g j`, it has collected
`G n = ∑_{j < n} g j` after `n` actions of its own, and it has a lower bound `L n` on `G n`. The
wrapper lets the algorithm act at a round if `L n + μ₀ m ≥ (1 - α) μ₀ (n + m + 1)`, where `n` and
`m` are the numbers of earlier rounds of the algorithm and of the system in use, and plays the
system in use otherwise. With `n_t` and `m_t` these numbers after `t` rounds:

* if `μ₀ ≥ 0`, `α ≥ 0`, `g j ≥ 0` and `L n ≤ G n` for all `j` and `n`, then for every `t`,
  `n_t + m_t = t` and `G (n_t) + μ₀ m_t ≥ (1 - α) μ₀ t`: the constraint is never violated;
* if `μ₀ > 0`, `α > 0`, `μ* ≥ μ₀`, `L n ≤ G n` and `L n ≥ μ* n - c √n` for all `n`, then for
  every `T` the system in use is played at most
  `B = 1 + (c² / (4 (α μ₀ + μ* - μ₀)) + (1 - α) μ₀) / (α μ₀)` times, a number that does not grow
  with `T`; if moreover `c ≥ 0`, the loss with respect to `μ* T` is at most
  `c √T + (μ* - μ₀) B`.

With the other numbers fixed, `B` grows like `1 / α` as `α` decreases to `0` when `μ* > μ₀`, and
like `1 / α²` when `μ* = μ₀` and `c ≠ 0`.

Typically `μ*` is the best mean reward available to the algorithm and `c √n` bounds its regret
plus the width of its confidence bounds, as for UCB-like algorithms with high probability; the
statements are for the mean rewards, and the probability that the bounds hold is not formalized.

## Statements

* `keeping_a_baseline_safe`: the constraint holds at every round.
* `keeping_a_baseline_regret`: the number of rounds of the system in use and the loss.

## References

* Y. Wu, R. Shariff, T. Lattimore and Cs. Szepesvári, *Conservative Bandits*, International
  Conference on Machine Learning, 2016 (arXiv:1602.04282v1) (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.KeepingABaseline

/-- **Rounds of a bandit algorithm under a wrapper that keeps a baseline.** For real numbers $L_n$,
$n \in \mathbb N$, and real numbers $\mu_0$ and $\alpha$, the pairs $(n_t, m_t)$ of natural numbers
with $(n_0, m_0) = (0, 0)$ and $(n_{t+1}, m_{t+1}) = (n_t + 1, m_t)$ if $(1 - \alpha) \mu_0 (n_t +
m_t + 1) \le L_{n_t} + \mu_0 m_t$, and $(n_t, m_t + 1)$ otherwise. With $L_n$ a lower bound on the
reward collected by the algorithm after $n$ actions of its own and $\mu_0$ the mean reward per round
of the system in use, $n_t$ and $m_t$ count the rounds, among the first $t$, in which the algorithm
acted and in which the system in use was played.

Source: the rule that plays the system in use when a lower bound on the collected reward would
violate the constraint is that of Y. Wu, R. Shariff, T. Lattimore and Cs. Szepesvári, *Conservative
Bandits*, International Conference on Machine Learning, 2016 (arXiv:1602.04282v1), Algorithm 1
(p. 5) and the safe-playing strategy of Section 4 (p. 7) (not read; unverified), there for a bandit
algorithm with confidence bounds; written here for any lower bounds $L_n$. -/
noncomputable def baselineState (L : ℕ → ℝ) (μ₀ α : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let q := baselineState L μ₀ α t
    if (1 - α) * μ₀ * (q.1 + q.2 + 1) ≤ L q.1 + μ₀ * q.2 then (q.1 + 1, q.2)
    else (q.1, q.2 + 1)

-- One round of the wrapper.
private theorem baselineState_succ (L : ℕ → ℝ) (μ₀ α : ℝ) (t : ℕ) :
    baselineState L μ₀ α (t + 1) =
      if (1 - α) * μ₀ * ((baselineState L μ₀ α t).1 + (baselineState L μ₀ α t).2 + 1) ≤
          L (baselineState L μ₀ α t).1 + μ₀ * (baselineState L μ₀ α t).2 then
        ((baselineState L μ₀ α t).1 + 1, (baselineState L μ₀ α t).2)
      else ((baselineState L μ₀ α t).1, (baselineState L μ₀ α t).2 + 1) := rfl

-- After `t` rounds, the numbers of rounds of the algorithm and of the baseline add up to `t`.
private theorem baselineState_add (L : ℕ → ℝ) (μ₀ α : ℝ) (t : ℕ) :
    (baselineState L μ₀ α t).1 + (baselineState L μ₀ α t).2 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [baselineState_succ]
    split_ifs <;> simp only <;> omega

-- `c √n - x n ≤ c² / (4 x)` for `x > 0`.
private theorem mul_sqrt_sub_le (c x : ℝ) (hx : 0 < x) (n : ℕ) :
    c * Real.sqrt n - x * n ≤ c ^ 2 / (4 * x) := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  set r := Real.sqrt n with hr
  rw [le_div_iff₀ (by positivity), ← hs]
  nlinarith [sq_nonneg (2 * x * r - c)]

/-- **The wrapper never lets the total reward fall below a fraction 1 − α of the baseline.** A
system in use has a known mean reward $\mu_0$ per round. A bandit algorithm runs under a
wrapper: at each round either the algorithm acts or the system in use is played. The $j$-th action
of the algorithm, $j = 0, 1, \dots$, has mean reward $g_j$; after $n$ actions of its own the
algorithm has collected $G_n = \sum_{j < n} g_j$ and has a lower bound $L_n$ on it. After a round
in which the algorithm has acted $n$ times and the system in use $m$ times, the algorithm acts at
the next round if $L_n + \mu_0 m \ge (1 - \alpha) \mu_0 (n + m + 1)$, and the system in use is
played otherwise. Write $n_t$ and $m_t$ for these numbers after $t$ rounds. Suppose
$\mu_0 \ge 0$, $\alpha \ge 0$, $g_j \ge 0$ for every $j$ and $L_n \le G_n$ for every $n$. Then for
every $t$:

1. $n_t + m_t = t$;
2. $G_{n_t} + \mu_0 m_t \ge (1 - \alpha) \mu_0 t$.

Source: a deterministic form of the safety results of Y. Wu, R. Shariff, T. Lattimore and Cs.
Szepesvári, *Conservative Bandits*, International Conference on Machine Learning, 2016
(arXiv:1602.04282v1) (not read; unverified): Theorem 2 (p. 5; proof in Appendix A, p. 10) for
Algorithm 1 with lower confidence bounds, and Theorem 7 (proof in Appendix C, p. 12) for the
safe-playing strategy of Section 4 (p. 7), which uses the same test and shows that the constraint
holds at every round. Derived here: the statement for any lower bounds $L_n \le G_n$ on the mean
rewards. -/
theorem keeping_a_baseline_safe (g L : ℕ → ℝ) {μ₀ α : ℝ} (hμ₀ : 0 ≤ μ₀) (hα : 0 ≤ α)
    (hg : ∀ j, 0 ≤ g j) (hL : ∀ n, L n ≤ ∑ j ∈ range n, g j) (t : ℕ) :
    (baselineState L μ₀ α t).1 + (baselineState L μ₀ α t).2 = t ∧
      (1 - α) * μ₀ * t ≤
        ∑ j ∈ range (baselineState L μ₀ α t).1, g j + μ₀ * (baselineState L μ₀ α t).2 := by
  refine ⟨baselineState_add L μ₀ α t, ?_⟩
  induction t with
  | zero => simp [baselineState]
  | succ t ih =>
    have hadd := baselineState_add L μ₀ α t
    set n := (baselineState L μ₀ α t).1 with hn
    set m := (baselineState L μ₀ α t).2 with hm
    have hadd' : (n : ℝ) + m = t := by exact_mod_cast hadd
    rw [baselineState_succ]
    split_ifs with hact
    · -- The algorithm acts: its new reward is nonnegative and the test held.
      simp only
      rw [Finset.sum_range_succ]
      have h1 := hL n
      have h2 := hg n
      push_cast
      rw [← hadd']
      linarith
    · -- The baseline is used: it adds `μ₀ ≥ (1 - α) μ₀`.
      simp only
      push_cast
      have : 0 ≤ α * μ₀ := mul_nonneg hα hμ₀
      nlinarith

/-- **With lower bounds of at least $\mu^* n - c \sqrt{n}$, the baseline is played a bounded number
of times, and for $c \ge 0$ the loss is at most $c \sqrt{T}$ plus a constant.** A system in use has
a known mean reward $\mu_0$ per round. A bandit algorithm runs under a wrapper: at each round
either the algorithm acts or the system in use is played. The $j$-th action of the algorithm,
$j = 0, 1, \dots$, has mean reward $g_j$; after $n$ actions of its own the algorithm has collected
$G_n = \sum_{j < n} g_j$ and has a lower bound $L_n$ on it. After a round in which the algorithm
has acted $n$ times and the system in use $m$ times, the algorithm acts at the next round if
$L_n + \mu_0 m \ge (1 - \alpha) \mu_0 (n + m + 1)$, and the system in use is played otherwise.
Write $n_t$ and $m_t$ for these numbers after $t$ rounds. Suppose $\mu_0 > 0$, $\alpha > 0$,
$\mu^* \ge \mu_0$, and $L_n \le G_n$ and $L_n \ge \mu^* n - c \sqrt{n}$ for every $n$. Let $B = 1 +
\big(c^2 / (4 (\alpha \mu_0 + \mu^* - \mu_0)) + (1 - \alpha) \mu_0\big) / (\alpha \mu_0)$. Then for
every $T$:

1. $m_T \le B$;
2. if $c \ge 0$, then $\mu^* T - (G_{n_T} + \mu_0 m_T) \le c \sqrt{T} + (\mu^* - \mu_0) B$.

Source: a deterministic form of the regret bounds of Y. Wu, R. Shariff, T. Lattimore and Cs.
Szepesvári, *Conservative Bandits*, International Conference on Machine Learning, 2016
(arXiv:1602.04282v1) (not read; unverified): Theorem 2 (p. 5; proof in Appendix A, p. 10), whose
proof bounds the rounds of the system in use through the last such round and the bound $a x^2 + b x
\le -b^2/(4a)$ for $a < 0$, the argument used here, and Theorem 7 (proof in Appendix C, p. 12), by
which an algorithm with an anytime regret bound $\hat R_t$ pays only an additive constant, a regret
of at most $t_0 + \hat R_n$. Derived here: the statement for lower bounds $L_n \ge \mu^* n - c\sqrt
n$, with the explicit constant $B$. -/
theorem keeping_a_baseline_regret (g L : ℕ → ℝ) {μ₀ μs α c : ℝ} (hμ₀ : 0 < μ₀) (hα : 0 < α)
    (hμs : μ₀ ≤ μs) (hL : ∀ n, L n ≤ ∑ j ∈ range n, g j)
    (hlow : ∀ n : ℕ, μs * n - c * Real.sqrt n ≤ L n) (T : ℕ) :
    let q := baselineState L μ₀ α T
    let B := 1 + (c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) + (1 - α) * μ₀) / (α * μ₀)
    (q.2 : ℝ) ≤ B ∧
      (0 ≤ c → μs * T - (∑ j ∈ range q.1, g j + μ₀ * q.2) ≤ c * Real.sqrt T + (μs - μ₀) * B) := by
  intro q B
  have hx : 0 < α * μ₀ + (μs - μ₀) := by nlinarith [mul_pos hα hμ₀]
  have hαμ : 0 < α * μ₀ := mul_pos hα hμ₀
  -- The number of baseline rounds stays below `B`.
  have hm : ∀ t, ((baselineState L μ₀ α t).2 : ℝ) ≤ B := by
    intro t
    induction t with
    | zero =>
      simp only [baselineState, CharP.cast_eq_zero, B]
      have h1 : 0 ≤ c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) := by positivity
      have h2 : (1 - α) * μ₀ / (α * μ₀) = 1 / α - 1 := by field_simp
      have h3 : 0 ≤ (c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) + (1 - α) * μ₀) / (α * μ₀) + 1 := by
        rw [add_div, h2]
        have : 0 < 1 / α := by positivity
        have : 0 ≤ c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) / (α * μ₀) := by positivity
        linarith
      linarith
    | succ t ih =>
      set n := (baselineState L μ₀ α t).1 with hn
      set m := (baselineState L μ₀ α t).2 with hmm
      rw [baselineState_succ]
      split_ifs with hact
      · exact ih
      · -- The test failed, so `α μ₀ m < c √n - (α μ₀ + Δ₀) n + (1 - α) μ₀`.
        simp only
        push_cast
        push Not at hact
        have h1 := hlow n
        have h2 := mul_sqrt_sub_le c (α * μ₀ + (μs - μ₀)) hx n
        have h3 : α * μ₀ * m < c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) + (1 - α) * μ₀ := by
          nlinarith
        have h4 : (m : ℝ) < (c ^ 2 / (4 * (α * μ₀ + (μs - μ₀))) + (1 - α) * μ₀) / (α * μ₀) := by
          rw [lt_div_iff₀ hαμ]; linarith
        simp only [B]
        linarith
  refine ⟨hm T, fun hc ↦ ?_⟩
  -- The regret: `μ* T - (G_n + μ₀ m) = (μ* n - G_n) + Δ₀ m`.
  have hadd : ((q.1 : ℕ) : ℝ) + q.2 = T := by exact_mod_cast baselineState_add L μ₀ α T
  have hG : μs * q.1 - c * Real.sqrt q.1 ≤ ∑ j ∈ range q.1, g j := (hlow q.1).trans (hL q.1)
  have haddN := baselineState_add L μ₀ α T
  have hsq : Real.sqrt q.1 ≤ Real.sqrt T :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by simp only [q]; omega : q.1 ≤ T))
  have hB := mul_le_mul_of_nonneg_left (hm T) (sub_nonneg.2 hμs)
  have hcs := mul_le_mul_of_nonneg_left hsq hc
  have e : μs * T = μs * q.1 + μs * q.2 := by rw [← hadd]; ring
  have e2 : (μs - μ₀) * (q.2 : ℝ) = μs * q.2 - μ₀ * q.2 := by ring
  linarith

end Cslib.MachineLearning.KeepingABaseline
