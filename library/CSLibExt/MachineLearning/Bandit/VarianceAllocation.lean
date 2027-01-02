/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UCB.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Adaptive allocation for estimating means: an arm of zero variance

To estimate the means of two arms from `n` samples, the allocation rule with Chernoff–Hoeffding
indices pulls each arm twice and then, in each round, an arm with the largest index `(v + c / √s) /
s`, with `c > 0`, where `s` is the number of samples of the arm and `v` their empirical variance.
When the second arm always gives the same reward, its index is `c / s^{3/2}`, and the rule still
pulls it at least of order `min ((c n)^{2/3}, n)` times for rewards in `[0, 1]`, and at most of
order `(c n / v)^{2/3}` times when the empirical variances of the first arm stay above `v > 0`,
although one sample would suffice.

* `count_le`: a run exists for every reward sequence, and every run satisfies three bounds that
  relate the counts `N₁`, `N₂` of the two arms after `n` rounds to the empirical variances of the
  first arm.
* `IsRun.count_ge`: for rewards in `[0, 1]` and `n ≥ 6`, `N₂³ ≥ min (c² (n - 3)², (n - 3)³ / 32)`,
  so `N₂ ≥ n^{2/3} / 5` when `c ≥ 1/5`; and `N₂ ≤ max (s₀, 1 + (c n / v)^{2/3})` when the empirical
  variances of the first arm are at least `v > 0` from `s₀` to `n` samples.

A run is given by its properties (`IsRun`), so the results hold for every way of breaking ties and
for every sequence of rewards, without probability.

## References

* A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-confidence-bound
  algorithms for active learning in multi-armed bandits*, arXiv:1507.04523, 2015
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.VarianceAllocation

/-- **Empirical mean of the first rewards of a sequence.** For real rewards $x_0, x_1, \dots$ and a
natural number $s$, the empirical mean of the first $s$ rewards is $\bar x_s = \frac1s \sum_{i < s}
x_i$, read as $0$ for $s = 0$. It is `UCB.empMean`.

Source: introduced here as notation. -/
noncomputable abbrev empMean (x : ℕ → ℝ) (s : ℕ) : ℝ := UCB.empMean x s

/-- **Empirical variance of the first rewards of a sequence, with the divisor $s$.** For real
rewards $x_0, x_1, \dots$ and a natural number $s$, the empirical variance of the first $s$ rewards
is $v_s = \frac1s \sum_{i < s} x_i^2 - \bar x_s^2$, where $\bar x_s$ is their empirical mean; both
quotients are read as $0$ for $s = 0$, so that $v_0 = 0$.

Source: the estimator of the variance used by the rule CH-AS of A. Carpentier, A. Lazaric, M.
Ghavamzadeh, R. Munos, P. Auer and A. Antos, *Upper-confidence-bound algorithms for active learning
in multi-armed bandits*, arXiv:1507.04523, 2015, Section 3.1. -/
noncomputable def empVar (x : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ i ∈ range s, x i ^ 2) / s - empMean x s ^ 2

/-- **Chernoff–Hoeffding index of an arm.** For real numbers $c$ and $v$ and a natural number $s$,
the index of an arm with $s$ samples and empirical variance $v$ is $B(v, s) = (v + c/\sqrt s)/s$,
where a quotient by $0$ is read as $0$, so that $B(v, 0) = 0$.

Source: the index of the rule CH-AS of A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer
and A. Antos, *Upper-confidence-bound algorithms for active learning in multi-armed bandits*,
arXiv:1507.04523, 2015, Section 3.1 and Figure 1, p. 4, with $c = 3\sqrt{\log(1/\delta)/2}$ for its
confidence parameter $\delta$. -/
noncomputable def chIndex (c v : ℝ) (s : ℕ) : ℝ := (v + c / √(s : ℝ)) / s

/-- **A run of Chernoff–Hoeffding allocation on two arms, the second of zero variance.** Let $x_0,
x_1, \dots$ be the real rewards of the first arm in the order of its pulls, $c$ a real number, $v_s$
the empirical variance of the first $s$ rewards and $B(v, s) = (v + c/\sqrt s)/s$ the index. A
sequence $T(t)$ of natural numbers, the number of pulls of the first arm in the first $t$ rounds, is
a run if $T(4) = 2$ and, for every $t \ge 4$, either $T(t+1) = T(t) + 1$ and $B(0, t - T(t)) \le
B(v_{T(t)}, T(t))$, or $T(t+1) = T(t)$ and $B(v_{T(t)}, T(t)) \le B(0, t - T(t))$; ties may be
broken in any way.

Source: the rule CH-AS of A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos,
*Upper-confidence-bound algorithms for active learning in multi-armed bandits*, arXiv:1507.04523,
2015, Section 3.1 and Figure 1, p. 4, for two arms; adapted: the second arm has empirical variance
$0$, and the run is given by its properties. -/
structure IsRun (x : ℕ → ℝ) (c : ℝ) (T : ℕ → ℕ) : Prop where
  /-- **The first four rounds of a run pull each arm twice.** The number of pulls of the first arm
  after four rounds is $T(4) = 2$. -/
  init : T 4 = 2
  /-- **Every later round of a run pulls an arm of largest index.** For every $t \ge 4$, either
  $T(t+1) = T(t) + 1$ and $B(0, t - T(t)) \le B(v_{T(t)}, T(t))$, or $T(t+1) = T(t)$ and
  $B(v_{T(t)}, T(t)) \le B(0, t - T(t))$. -/
  step : ∀ t, 4 ≤ t →
    (T (t + 1) = T t + 1 ∧ chIndex c 0 (t - T t) ≤ chIndex c (empVar x (T t)) (T t)) ∨
    (T (t + 1) = T t ∧ chIndex c (empVar x (T t)) (T t) ≤ chIndex c 0 (t - T t))

/-- **The run of Chernoff–Hoeffding allocation that breaks ties in favour of the first arm.** Let
$x_0, x_1, \dots$ be real rewards of the first arm, $c$ a real number, $v_s$ the empirical variance
of the first $s$ rewards and $B(v, s) = (v + c/\sqrt s)/s$. The run is $T(0) = 0$, $T(t) = \lfloor
t/2 \rfloor$ for $1 \le t \le 4$, and, for $t \ge 4$, $T(t+1) = T(t) + 1$ if $B(0, t - T(t)) \le
B(v_{T(t)}, T(t))$ and $T(t+1) = T(t)$ otherwise.

Source: introduced here. -/
noncomputable def run (x : ℕ → ℝ) (c : ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if t + 1 ≤ 4 then (t + 1) / 2 else
      if chIndex c 0 (t - run x c t) ≤ chIndex c (empVar x (run x c t)) (run x c t) then
        run x c t + 1 else run x c t

variable {x : ℕ → ℝ} {c : ℝ} {T : ℕ → ℕ}

/-! ### Elementary facts -/

-- The empirical variance is nonnegative.
private theorem empVar_nonneg (x : ℕ → ℝ) (s : ℕ) : 0 ≤ empVar x s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [empVar, UCB.empMean]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h := sq_sum_le_card_mul_sum_sq (s := range s) (f := x)
  rw [card_range] at h
  unfold empVar empMean UCB.empMean
  rw [div_pow, sub_nonneg, div_le_div_iff₀ (by positivity) hs']
  nlinarith

-- For rewards in `[0, 1]`, the empirical variance is at most `1/4`.
private theorem empVar_le (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) : empVar x s ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [empVar, UCB.empMean]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : ∑ i ∈ range s, x i ^ 2 ≤ ∑ i ∈ range s, x i :=
    sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
  have : empVar x s ≤ empMean x s - empMean x s ^ 2 := by
    unfold empVar empMean UCB.empMean
    have := div_le_div_of_nonneg_right hsq hs'.le
    linarith
  nlinarith [sq_nonneg (empMean x s - 1 / 2)]

-- The empirical variance of one reward is `0`.
private theorem empVar_one (x : ℕ → ℝ) : empVar x 1 = 0 := by
  simp [empVar, UCB.empMean]

-- The index of an arm of zero empirical variance with `r` samples is `c / (r √r)`.
private theorem chIndex_zero (c : ℝ) (r : ℕ) : chIndex c 0 r = c / ((r : ℝ) * √(r : ℝ)) := by
  rw [chIndex, zero_add, div_div, mul_comm]

-- The index of an arm is at least that with zero empirical variance.
private theorem chIndex_zero_le (c v : ℝ) (hv : 0 ≤ v) (s : ℕ) :
    chIndex c 0 s ≤ chIndex c v s := by
  unfold chIndex
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg s)

-- `u ↦ u √u` is monotone on `[0, ∞)`.
private theorem mul_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a * √a ≤ b * √b :=
  mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (ha.trans hab)

-- The comparison of two indices of zero empirical variance.
private theorem le_of_chIndex_zero_le (hc : 0 < c) {r q : ℕ} (hr : 1 ≤ r)
    (h : chIndex c 0 r ≤ chIndex c 0 q) : q ≤ r := by
  rw [chIndex_zero, chIndex_zero] at h
  by_contra hqr
  push Not at hqr
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : (r : ℝ) < q := by exact_mod_cast hqr
  have h1 : 0 < (r : ℝ) * √(r : ℝ) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  have h2 : (r : ℝ) * √(r : ℝ) < (q : ℝ) * √(q : ℝ) :=
    mul_lt_mul hq' (Real.sqrt_le_sqrt hq'.le) (Real.sqrt_pos.2 (by linarith)) (by linarith)
  have := div_lt_div_of_pos_left hc h1 h2
  linarith

/-! ### Counts along a run -/

-- After the first four rounds, both arms have been pulled at least twice.
private theorem IsRun.two_le (hrun : IsRun x c T) :
    ∀ t, 4 ≤ t → 2 ≤ T t ∧ T t + 2 ≤ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [hrun.init]; omega
  | succ t ht ih =>
    rcases hrun.step t ht with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

-- If the first arm was pulled after the first four rounds, its last pull was at a round `t + 1`
-- with `T t + 1 = T n` and at most `n - T n` pulls of the second arm before it.
private theorem IsRun.last_one (hrun : IsRun x c T) :
    ∀ n, 4 ≤ n → 3 ≤ T n → ∃ t, 4 ≤ t ∧ t < n ∧ T (t + 1) = T t + 1 ∧ T t + 1 = T n ∧
      t - T t ≤ n - T n ∧
      chIndex c 0 (t - T t) ≤ chIndex c (empVar x (T t)) (T t) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [hrun.init]; omega
  | succ n hn ih =>
    intro h3
    have h2 := hrun.two_le n hn
    rcases hrun.step n hn with ⟨h, hB⟩ | ⟨h, -⟩
    · exact ⟨n, hn, by omega, h, h.symm, by omega, hB⟩
    · obtain ⟨t, ht4, htn, hs, heq, hle, hB⟩ := ih (by omega)
      exact ⟨t, ht4, by omega, hs, by omega, by omega, hB⟩

-- If the second arm was pulled after the first four rounds, its last pull was at a round `t + 1`
-- with `t - T t + 1 = n - T n` and `T t ≤ T n`.
private theorem IsRun.last_two (hrun : IsRun x c T) :
    ∀ n, 4 ≤ n → 3 ≤ n - T n → ∃ t, 4 ≤ t ∧ t < n ∧ t - T t + 1 = n - T n ∧ T t ≤ T n ∧
      chIndex c (empVar x (T t)) (T t) ≤ chIndex c 0 (t - T t) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [hrun.init]; omega
  | succ n hn ih =>
    intro h3
    have h2 := hrun.two_le n hn
    rcases hrun.step n hn with ⟨h, -⟩ | ⟨h, hB⟩
    · obtain ⟨t, ht4, htn, heq, hle, hB⟩ := ih (by omega)
      exact ⟨t, ht4, by omega, by omega, by omega, hB⟩
    · exact ⟨n, hn, by omega, by omega, by omega, hB⟩

/-! ### The bounds on the counts -/

-- The run that breaks ties in favour of the first arm is a run.
private theorem isRun_run (x : ℕ → ℝ) (c : ℝ) : IsRun x c (run x c) where
  init := by simp [run]
  step t ht := by
    have e : run x c (t + 1) = if chIndex c 0 (t - run x c t) ≤
        chIndex c (empVar x (run x c t)) (run x c t) then run x c t + 1 else run x c t := by
      rw [run]
      simp only [show ¬ t + 1 ≤ 4 by omega, ↓reduceIte]
    split_ifs at e with h
    · exact Or.inl ⟨e, h⟩
    · exact Or.inr ⟨e, (not_le.1 h).le⟩

-- The three bounds of the counts along a run.
private theorem IsRun.count_le (hrun : IsRun x c T) (hc : 0 < c) {n : ℕ} (hn : 4 ≤ n) :
    n - T n ≤ T n + 1 ∧
    (3 ≤ T n → c * ((T n - 1 : ℕ) : ℝ) ≤
      ((n - T n : ℕ) : ℝ) * √((n - T n : ℕ) : ℝ) *
        (empVar x (T n - 1) + c / √((T n - 1 : ℕ) : ℝ))) ∧
    (3 ≤ n - T n → ∃ s, n - T n - 1 ≤ s ∧ s ≤ T n ∧
      ((n - T n - 1 : ℕ) : ℝ) * √((n - T n - 1 : ℕ) : ℝ) *
        (empVar x s + c / √(s : ℝ)) ≤ c * s) := by
  have h2 := hrun.two_le n hn
  -- the last pull of the second arm
  have hlast2 : 3 ≤ n - T n → ∃ s, n - T n - 1 ≤ s ∧ s ≤ T n ∧
      chIndex c (empVar x s) s ≤ chIndex c 0 (n - T n - 1) := fun h3 ↦ by
    obtain ⟨t, ht4, -, heq, hle, hB⟩ := hrun.last_two n hn h3
    have h2t := hrun.two_le t ht4
    have hr : t - T t = n - T n - 1 := by omega
    rw [hr] at hB
    refine ⟨T t, ?_, hle, hB⟩
    have := (chIndex_zero_le c _ (empVar_nonneg x (T t)) (T t)).trans hB
    exact le_of_chIndex_zero_le hc (by omega) this
  refine ⟨?_, fun h3 ↦ ?_, fun h3 ↦ ?_⟩
  · by_cases h3 : 3 ≤ n - T n
    · obtain ⟨s, hs1, hs2, -⟩ := hlast2 h3
      omega
    · omega
  · obtain ⟨t, ht4, -, -, heq, hle, hB⟩ := hrun.last_one n hn h3
    have h2t := hrun.two_le t ht4
    have hm : T t = T n - 1 := by omega
    have hrle : t - T t ≤ n - T n := hle
    have hr2' : 2 ≤ t - T t := by omega
    generalize t - T t = r at hB hrle hr2'
    rw [hm] at hB
    set m := T n - 1
    set N := n - T n
    have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2'
    have hrN : (r : ℝ) ≤ N := by exact_mod_cast hrle
    have hrr : 0 < (r : ℝ) * √(r : ℝ) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
    have hNN : (r : ℝ) * √(r : ℝ) ≤ (N : ℝ) * √(N : ℝ) := mul_sqrt_le (by linarith) hrN
    rw [chIndex_zero, chIndex, div_le_div_iff₀ hrr (by linarith)] at hB
    have hv : 0 ≤ empVar x m + c / √(m : ℝ) :=
      add_nonneg (empVar_nonneg x m) (div_nonneg hc.le (Real.sqrt_nonneg _))
    nlinarith
  · obtain ⟨s, hs1, hs2, hB⟩ := hlast2 h3
    refine ⟨s, hs1, hs2, ?_⟩
    set N := n - T n - 1
    have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have hs : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
    have hNN : 0 < (N : ℝ) * √(N : ℝ) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
    rw [chIndex_zero, chIndex, div_le_div_iff₀ (by linarith) hNN] at hB
    linarith

/-- **Bounds on the numbers of pulls of Chernoff–Hoeffding allocation when one of two arms has zero
variance.** Consider two arms: the second always gives the same reward, and the first gives the real
rewards $x_0, x_1, \dots$ in the order of its pulls. For $s \ge 1$ let
$\bar x_s = \frac1s \sum_{i<s} x_i$ and $v_s = \frac1s \sum_{i<s} x_i^2 - \bar x_s^2$ be the
empirical mean and variance of its first $s$ rewards. For $c > 0$, the index of an arm with
$s \ge 1$ samples and empirical variance $v$ is $B(v, s) = (v + c/\sqrt s)/s$; the second arm has
empirical variance $0$. A run is a sequence $T(t)$, the number of pulls of the first arm in the
first $t$ rounds, such that $T(4) = 2$ (the first four rounds pull each arm twice) and, for every
$t \ge 4$, round $t + 1$ pulls an arm of largest index: either $T(t+1) = T(t) + 1$ and
$B(0, t - T(t)) \le B(v_{T(t)}, T(t))$, or $T(t+1) = T(t)$ and
$B(v_{T(t)}, T(t)) \le B(0, t - T(t))$; ties may be broken in any way. After $n \ge 4$ rounds, let
$N_1 = T(n)$ and $N_2 = n - T(n)$ be the numbers of pulls of the two arms. Then:

1. there is a run, the one that pulls the first arm on ties;
2. every run satisfies $N_2 \le N_1 + 1$;
3. if $N_1 \ge 3$, then $c\, m \le N_2^{3/2} \bigl(v_m + c/\sqrt m\bigr)$ for $m = N_1 - 1$;
4. if $N_2 \ge 3$, then $(N_2 - 1)^{3/2} \bigl(v_s + c/\sqrt s\bigr) \le c\, s$ for some $s$ with
   $N_2 - 1 \le s \le N_1$.

Source: A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos,
*Upper-confidence-bound algorithms for active learning in multi-armed bandits*, arXiv:1507.04523,
2015 (Section 3.1, Figure 1, p. 4). The rule is their CH-AS for two arms, with $c =
3\sqrt{\log(1/\delta)/2}$ for their confidence parameter $\delta \in (0, 1)$. Derived here: the
bounds, at the last pulls of the two arms, and the proofs. -/
theorem count_le (x : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    IsRun x c (run x c) ∧ ∀ T : ℕ → ℕ, IsRun x c T → ∀ n, 4 ≤ n →
      n - T n ≤ T n + 1 ∧
      (3 ≤ T n → c * ((T n - 1 : ℕ) : ℝ) ≤
        ((n - T n : ℕ) : ℝ) * √((n - T n : ℕ) : ℝ) *
          (empVar x (T n - 1) + c / √((T n - 1 : ℕ) : ℝ))) ∧
      (3 ≤ n - T n → ∃ s, n - T n - 1 ≤ s ∧ s ≤ T n ∧
        ((n - T n - 1 : ℕ) : ℝ) * √((n - T n - 1 : ℕ) : ℝ) *
          (empVar x s + c / √(s : ℝ)) ≤ c * s) :=
  ⟨isRun_run x c, fun _ hrun _ hn ↦ hrun.count_le hc hn⟩

/-- **For rewards in $[0, 1]$, $n \ge 6$ and $c \ge 1/5$, Chernoff–Hoeffding allocation pulls an arm
of zero variance at least $n^{2/3}/5$ times in $n$ rounds.** Consider two arms: the second always
gives the same reward, and the first gives the real rewards $x_0, x_1, \dots$ in the order of its
pulls. For $s \ge 1$ let $\bar x_s = \frac1s \sum_{i<s} x_i$ and
$v_s = \frac1s \sum_{i<s} x_i^2 - \bar x_s^2$ be the empirical mean and variance of its first $s$
rewards. For $c > 0$, the index of an arm with $s \ge 1$ samples and empirical variance $v$ is
$B(v, s) = (v + c/\sqrt s)/s$; the second arm has empirical variance $0$. A run is a sequence
$T(t)$, the number of pulls of the first arm in the first $t$ rounds, such that $T(4) = 2$ (the
first four rounds pull each arm twice) and, for every $t \ge 4$, round $t + 1$ pulls an arm of
largest index: either $T(t+1) = T(t) + 1$ and $B(0, t - T(t)) \le B(v_{T(t)}, T(t))$, or
$T(t+1) = T(t)$ and $B(v_{T(t)}, T(t)) \le B(0, t - T(t))$; ties may be broken in any way. After
$n \ge 4$ rounds, let $N_1 = T(n)$ and $N_2 = n - T(n)$ be the numbers of pulls of the two arms.
Suppose that the rewards $x_i$ lie in $[0, 1]$, and let $n \ge 6$. Then for every run:

1. $N_2^3 \ge \min\bigl(c^2 (n-3)^2, (n-3)^3/32\bigr)$;
2. if $c \ge 1/5$, then $N_2^3 \ge n^2/125$, that is, $N_2 \ge n^{2/3}/5$;
3. if $v > 0$ and $v_s \ge v$ for every $s$ with $s_0 \le s \le n$, then $N_2 \le s_0$ or
   $(N_2 - 1)^3 v^2 \le c^2 n^2$, that is, $N_2 \le 1 + (c n / v)^{2/3}$.

Source: A. Carpentier, A. Lazaric, M. Ghavamzadeh, R. Munos, P. Auer and A. Antos,
*Upper-confidence-bound algorithms for active learning in multi-armed bandits*, arXiv:1507.04523,
2015 (Section 3.1, Figure 1, p. 4; Theorem 1 and Remark 3, Section 3.2, p. 5). The rule is their
CH-AS for two arms, with $c = 3\sqrt{\log(1/\delta)/2}$; the bound of their Theorem 1 is vacuous
when an arm has variance $0$. Their Remark 3 conjectures that, when one of the two arms has variance
$0$ and the other variance $1/4$, the rule pulls the arm of variance $0$ at least $D n^{2/3}$ times
with high probability, for some constant $D > 0$. Item 2 proves this for every sequence of rewards
in $[0, 1]$, with $D = 1/5$, whenever $c \ge 1/5$, that is, $\delta \le e^{-2/225}$. Derived here:
the three bounds and the proofs. -/
theorem IsRun.count_ge (hrun : IsRun x c T) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c)
    {n : ℕ} (hn : 6 ≤ n) :
    min (c ^ 2 * ((n : ℝ) - 3) ^ 2) (((n : ℝ) - 3) ^ 3 / 32) ≤ ((n - T n : ℕ) : ℝ) ^ 3 ∧
    (1 / 5 ≤ c → (n : ℝ) ^ 2 ≤ 125 * ((n - T n : ℕ) : ℝ) ^ 3) ∧
    ∀ (v : ℝ) (s₀ : ℕ), 0 < v → (∀ s, s₀ ≤ s → s ≤ n → v ≤ empVar x s) →
      n - T n ≤ s₀ ∨ ((n - T n - 1 : ℕ) : ℝ) ^ 3 * v ^ 2 ≤ c ^ 2 * (n : ℝ) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hrun.count_le hc (n := n) (by omega)
  have hT := hrun.two_le n (by omega)
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  -- the lower bound
  have hB1 : min (c ^ 2 * ((n : ℝ) - 3) ^ 2) (((n : ℝ) - 3) ^ 3 / 32) ≤
      ((n - T n : ℕ) : ℝ) ^ 3 := by
    have h3n : 3 ≤ T n := by omega
    have hA := h2 h3n
    set m := T n - 1 with hm
    set N := n - T n with hN
    have hmn : ((n : ℝ) - 3) / 2 ≤ m := by
      have : 2 * m + 3 ≥ n := by omega
      have : (2 * m + 3 : ℝ) ≥ n := by exact_mod_cast this
      linarith
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hv := empVar_le hx m
    set w := √(m : ℝ) with hw
    have hw2 : w ^ 2 = m := Real.sq_sqrt (by linarith)
    have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
    set q := (N : ℝ) * √(N : ℝ) with hq
    have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hq2 : q ^ 2 = (N : ℝ) ^ 3 := by
      rw [hq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hA' : c * m ≤ q * (1 / 4 + c / w) := by
      have : q * (empVar x m + c / w) ≤ q * (1 / 4 + c / w) :=
        mul_le_mul_of_nonneg_left (by linarith) hq0
      linarith
    rw [← hq2]
    by_cases hcw : c / w ≤ 1 / 4
    · have : 2 * c * m ≤ q := by nlinarith
      have hcn : c * ((n : ℝ) - 3) ≤ q := by nlinarith
      have : (c * ((n : ℝ) - 3)) ^ 2 ≤ q ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hcn 2
      exact (min_le_left _ _).trans (by nlinarith)
    · push Not at hcw
      have hcw' : 1 / 4 < c / w := hcw
      have hlt : c * m < q * (2 * (c / w)) := by
        have hqpos : 0 < q := by
          by_contra hq'
          have : q = 0 := le_antisymm (not_lt.1 hq') hq0
          rw [this] at hA'
          nlinarith
        nlinarith
      have hcw2 : c / w * w = c := div_mul_cancel₀ c hw0.ne'
      have hmw : m * w < 2 * q := by
        have : c * m * w < q * (2 * (c / w)) * w := mul_lt_mul_of_pos_right hlt hw0
        have e : q * (2 * (c / w)) * w = 2 * q * c := by
          rw [show q * (2 * (c / w)) * w = 2 * q * (c / w * w) by ring, hcw2]
        rw [e] at this
        nlinarith
      have hm3 : (m : ℝ) ^ 3 < 4 * q ^ 2 := by
        have : (m * w) ^ 2 < (2 * q) ^ 2 := pow_lt_pow_left₀ hmw (by positivity) two_ne_zero
        nlinarith
      have : (((n : ℝ) - 3) / 2) ^ 3 ≤ (m : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hmn 3
      exact (min_le_right _ _).trans (by nlinarith)
  refine ⟨hB1, fun hc5 ↦ ?_, fun v s₀ hv0 hv ↦ ?_⟩
  · have hA : (n : ℝ) ^ 2 / 125 ≤ c ^ 2 * ((n : ℝ) - 3) ^ 2 := by
      have : (1 / 5) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc5 2
      nlinarith
    have hB : (n : ℝ) ^ 2 / 125 ≤ ((n : ℝ) - 3) ^ 3 / 32 := by nlinarith
    have := le_min hA hB
    linarith
  · by_cases hs : n - T n ≤ s₀
    · exact Or.inl hs
    right
    push Not at hs
    -- `s₀ ≥ 2`, since the empirical variance of one reward is `0`
    have hs₀ : 2 ≤ s₀ := by
      by_contra h
      push Not at h
      have := hv 1 (by omega) (by omega)
      rw [empVar_one] at this
      linarith
    obtain ⟨s, hs1, hs2, hB⟩ := h3 (by omega)
    have hvs := hv s (by omega) (by omega)
    set N := n - T n - 1
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    set q := (N : ℝ) * √(N : ℝ) with hq
    have hq0 : 0 ≤ q := mul_nonneg hN0 (Real.sqrt_nonneg _)
    have hq2 : q ^ 2 = (N : ℝ) ^ 3 := by
      rw [hq, mul_pow, Real.sq_sqrt hN0]
      ring
    have hsn : (s : ℝ) ≤ n := by exact_mod_cast (show s ≤ n by omega)
    have hcs : q * v ≤ c * n := by
      have : q * v ≤ q * (empVar x s + c / √(s : ℝ)) :=
        mul_le_mul_of_nonneg_left (by
          have := div_nonneg hc.le (Real.sqrt_nonneg (s : ℝ))
          linarith) hq0
      nlinarith
    rw [← hq2]
    have : (q * v) ^ 2 ≤ (c * n) ^ 2 := pow_le_pow_left₀ (by positivity) hcs 2
    nlinarith

end Cslib.MachineLearning.Bandit.VarianceAllocation
