/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import CSLibExt.MachineLearning.KMeans
import MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex
import MathlibExt.Probability.Distributions.PolyaUrn
import MathlibExt.Probability.Statistics.EstimationRisk

/-!
# The running mean as a forecaster

Every day one predicts a number by the mean of the numbers seen so far: a score, a win rate, the
baseline of a policy gradient. How much larger is the total squared error than that of the best
constant, chosen when all the numbers are known, and can another forecaster do better?

**Setting.** Numbers $x_0, x_1, \dots$ arrive one per day. On day $t$ a forecaster knows
$x_0, \dots, x_{t-1}$ and predicts a real number; a forecaster is any rule that maps the past
numbers to a prediction. The running mean predicts $c$ on day $0$ and
$m_t = (x_0 + \dots + x_{t-1})/t$ on day $t \ge 1$. Over $n$ days the regret is the total squared
error $\sum_{t<n} (x_t - p_t)^2$ of the predictions $p_t$ minus the least total squared error
$\min_a \sum_{t<n} (x_t - a)^2$ of a constant $a$ chosen after all the numbers are known. In the
exact formula and the upper bound the numbers are fixed, in any order, possibly chosen against the
forecaster; in the lower bound they are drawn from a Pólya urn; in the last result they are random,
uncorrelated, with one mean and one variance.

* `runningMean`: the prediction $c$ on day $0$ and $m_t$ on day $t \ge 1$.
* `regret`: the total squared error of predictions over $n$ days minus that of the best constant.
* `forecast`: the predictions of a forecaster, which sees on day $t$ the numbers of the days before
  $t$.
* `boolSeq`: a sequence of $n$ truth values as numbers $1$ and $0$, followed by zeros.
* `urnWeight`: the probability of a sequence of $n$ colours drawn from a Pólya urn that starts with
  $a \ge 1$ balls of each colour.
* `urnForecast`: the forecast $(a + k_t)/(2a + t)$ on day $t$, with $k_t$ the sum of the earlier
  numbers.
* `regret_spec`: for all predictions, the best constant is the mean of the $n$ numbers, and the
  regret is $\sum_{t<n} \bigl((x_t - p_t)^2 - \frac{t}{t+1} (x_t - m_t)^2\bigr)$.
* `regret_runningMean`: for $n \ge 1$ and all real numbers, the regret of the running mean is
  $(x_0 - c)^2 + \sum_{t=1}^{n-1} (x_t - m_t)^2/(t+1)$.
* `regret_runningMean_le`: for $n \ge 1$, numbers in $[0, 1]$ and $c = 1/2$, the regret is at most
  $\frac{1}{4} \log n + \frac{3}{2}$.
* `urn_mean_regret`: for natural numbers $a \ge 1$ and $n \ge 1$, every forecaster has mean regret
  over the urn at least $\frac{a}{2(2a+1)} \bigl(1 + \sum_{t<n} \frac{1}{t + 2a}\bigr)$, and the
  forecast $(a + k_t)/(2a + t)$ attains this mean.
* `exists_regret_ge`: every forecaster has a sequence of numbers $0$ or $1$ with regret at least
  that number; for every $c < 1/4$ and every $C$ there is a number $n$ of days such that every
  forecaster has a sequence of numbers $0$ or $1$ with regret above $c \log n + C$.
* `integral_regret_runningMean`: for $n \ge 1$ and square-integrable, uncorrelated random numbers
  with one mean $\mu$ and one variance $\sigma^2$, the mean regret of the running mean is
  $(\mu - c)^2 + \sigma^2 + \sigma^2 \sum_{k=1}^{n-1} 1/k$.

**Reading.** For numbers in $[0, 1]$, predicting by the running mean from $1/2$ costs, on every
sequence of $n \ge 1$ days, at most $\frac{1}{4} \log n + \frac{3}{2}$ in total squared error more
than the best constant chosen afterwards: over $1000$ days at most $\frac{1}{4} \log 1000 +
\frac{3}{2} < 3.23$, that is less than $0.0033$ per day on average over the days. The constant $1/4$
in front of $\log n$ is the best one: for every $c < 1/4$ and every $C$, some number $n$ of days
makes every forecaster pay more than $c \log n + C$ on some sequence of numbers $0$ or $1$. For
uncorrelated numbers with one mean $\mu$ and one variance $\sigma^2$, the mean regret is $(\mu -
c)^2 + \sigma^2 + \sigma^2 (1 + \frac{1}{2} + \dots + \frac{1}{n-1})$, the last sum being empty for
$n = 1$. Started at $1/2$, the running mean is also gradient descent on the losses $(x_t - a)^2$
with the steps $1/(2(t+1))$, which gives the bound $1 + \log n$ for numbers in $[0, 1]$, larger than
the one above for every $n \ge 2$.

**Not claimed:** other losses, numbers outside $[0, 1]$ in the upper bound, and the exact worst case
of the regret.

## References

* E. Hazan, *Introduction to Online Convex Optimization*, arXiv:1909.05207, Section 3.3, Theorem 3.3
  (not read; unverified).
* Casella–Berger, equation (7.3.1) (not read; unverified).
* F. Eggenberger, G. Pólya, *Über die Statistik verketteter Vorgänge*, Z. Angew. Math. Mech. 3
  (1923), 279–289 (not read; unverified), for the urn.
-/

@[expose] public section

namespace Cslib.MachineLearning.RunningMeanForecast

open Finset

/-- **For a real $c$ and real numbers $x_0, x_1, \dots$, the running mean predicts $c$ on day $0$
and $m_t = (x_0 + \dots + x_{t-1})/t$ on day $t \ge 1$.**

Source: introduced here. -/
noncomputable def runningMean (c : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = 0 then c else (∑ s ∈ range t, x s) / t

/-- **For real predictions $p_0, p_1, \dots$, real numbers $x_0, x_1, \dots$ and a number $n$ of
days, the regret is $\sup_a \sum_{t<n} \bigl((x_t - p_t)^2 - (x_t - a)^2\bigr)$: the total squared
error of the predictions minus the least total squared error of a constant $a$.**

The supremum is over all real $a$ and is attained at the mean of $x_0, \dots, x_{n-1}$; for
$n = 0$ the regret is $0$.

Source: introduced here. -/
noncomputable def regret (p x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ⨆ a : ℝ, ∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - a) ^ 2)

/-- **For a forecaster $F$, which maps a day $t$ and the numbers of the days before $t$ to a real
prediction, and real numbers $x_0, x_1, \dots$, the prediction on day $t$ is
$F_t(x_0, \dots, x_{t-1})$.**

Source: introduced here. -/
def forecast (F : (t : ℕ) → (Fin t → ℝ) → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  F t fun s => x s

section Deterministic

-- The squared deviations from `a` are those from the mean plus `n` times the squared offset
-- (the centroid identity of the k-means module, on the real line).
private theorem sum_sq_sub_eq (x : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    ∑ t ∈ range n, (x t - a) ^ 2 = ∑ t ∈ range n, (x t - (∑ s ∈ range n, x s) / n) ^ 2 +
      n * ((∑ s ∈ range n, x s) / n - a) ^ 2 := by
  have h := Cslib.MachineLearning.KMeans.sum_sq_eq x (range n) a
  simp only [Real.norm_eq_abs, sq_abs, Cslib.MachineLearning.KMeans.centroid, card_range,
    smul_eq_mul, inv_mul_eq_div] at h
  exact h

-- The squared deviations from the mean, as squares minus the squared sum over `n`.
private theorem sum_sq_sub_mean (x : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (x t - (∑ s ∈ range n, x s) / n) ^ 2 =
      ∑ t ∈ range n, x t ^ 2 - (∑ s ∈ range n, x s) ^ 2 / n := by
  have h := sum_sq_sub_eq x n 0
  simp only [sub_zero] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ) * ((∑ s ∈ range n, x s) / n) ^ 2 = (∑ s ∈ range n, x s) ^ 2 / n := by
    field_simp
  linarith [h, e]

-- The squared deviations from the mean, accumulated day by day (an update of the mean).
private theorem sum_sq_sub_mean_eq (x : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (x t - (∑ s ∈ range n, x s) / n) ^ 2 =
      ∑ t ∈ range n, t / (t + 1) * (x t - runningMean 0 x t) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun t => (t : ℝ) / (t + 1) * (x t - runningMean 0 x t) ^ 2), ← ih,
      sum_sq_sub_mean, sum_sq_sub_mean, sum_range_succ, sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [runningMean, hn.ne', ↓reduceIte]
    push_cast
    field_simp
    ring

/-- **For real predictions $p_0, p_1, \dots$, real numbers $x_0, x_1, \dots$ and a number $n$ of
days, the supremum over the constants in the regret is attained at the mean $\bar x$ of
$x_0, \dots, x_{n-1}$, and the regret equals
$\sum_{t<n} \bigl((x_t - p_t)^2 - \frac{t}{t+1} (x_t - m_t)^2\bigr)$, where $m_t$ is the mean of the
numbers before day $t$.**

Write $R = \sup_a \sum_{t<n} \bigl((x_t - p_t)^2 - (x_t - a)^2\bigr)$ for the regret, with the
supremum over all real $a$. Let $\bar x = (x_0 + \dots + x_{n-1})/n$, read as $0$ for $n = 0$, and
let $m_t = (x_0 + \dots + x_{t-1})/t$ for $t \ge 1$ and $m_0 = 0$. Then:

1. the supremum is a maximum;
2. $R = \sum_{t<n} \bigl((x_t - p_t)^2 - (x_t - \bar x)^2\bigr)$, the value at $a = \bar x$;
3. $R = \sum_{t<n} \bigl((x_t - p_t)^2 - \frac{t}{t+1} (x_t - m_t)^2\bigr)$.

Source: derived here. For $n \ge 1$, the identity $\sum_{t<n} (x_t - a)^2 = \sum_{t<n} (x_t - \bar
x)^2 + n (\bar x - a)^2$ behind items 1 and 2 also follows from the decomposition of a mean squared
error into variance and squared bias, for a day drawn uniformly among the first $n$ days, the
estimate $x$ of that day and the target $a$ (not formalized): G. Casella and R. L. Berger,
*Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1) (not read; unverified). -/
theorem regret_spec (p x : ℕ → ℝ) (n : ℕ) :
    IsGreatest (Set.range fun a : ℝ => ∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - a) ^ 2))
      (regret p x n) ∧
    regret p x n = ∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - (∑ s ∈ range n, x s) / n) ^ 2) ∧
    regret p x n =
      ∑ t ∈ range n, ((x t - p t) ^ 2 - t / (t + 1) * (x t - runningMean 0 x t) ^ 2) := by
  set m := (∑ s ∈ range n, x s) / n
  have hG : IsGreatest (Set.range fun a : ℝ => ∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - a) ^ 2))
      (∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - m) ^ 2)) := by
    refine ⟨⟨m, rfl⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    simp only [sum_sub_distrib]
    rw [sum_sq_sub_eq x n a]
    have : 0 ≤ (n : ℝ) * (m - a) ^ 2 := by positivity
    linarith
  have hr : regret p x n = ∑ t ∈ range n, ((x t - p t) ^ 2 - (x t - m) ^ 2) := by
    rw [regret, ← sSup_range]
    exact hG.csSup_eq
  refine ⟨hr ▸ hG, hr, ?_⟩
  rw [hr, sum_sub_distrib, sum_sub_distrib, sum_sq_sub_mean_eq]

/-- **For every real $c$, all real numbers $x_0, x_1, \dots$ and $n \ge 1$ days, the running mean,
which predicts $c$ on day $0$ and $m_t = (x_0 + \dots + x_{t-1})/t$ on day $t \ge 1$, has regret
$(x_0 - c)^2 + \sum_{t=1}^{n-1} (x_t - m_t)^2/(t+1)$ against the best constant.**

The regret is the total squared error $\sum_{t<n} (x_t - p_t)^2$ of the predictions $p_t$ minus the
least total squared error $\min_a \sum_{t<n} (x_t - a)^2$ of a constant. Nothing is random, and the
numbers may come in any order.

Source: derived here. -/
theorem regret_runningMean (c : ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    regret (runningMean c x) x n =
      (x 0 - c) ^ 2 + ∑ t ∈ Ico 1 n, (x t - runningMean c x t) ^ 2 / (t + 1) := by
  rw [(regret_spec _ x n).2.2, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  congr 1
  · simp [runningMean]
  · refine sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := by simp at ht; omega
    have hmean : runningMean 0 x t = runningMean c x t := by simp [runningMean, ht0]
    rw [hmean]
    have : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

-- The running mean of numbers in `[0, 1]` lies in `[0, 1]`.
private theorem runningMean_mem_Icc {x : ℕ → ℝ} {n : ℕ} (hx : ∀ t < n, x t ∈ Set.Icc 0 1)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) : runningMean (1 / 2) x t ∈ Set.Icc 0 1 := by
  have ht0 : t ≠ 0 := by omega
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  simp only [runningMean, ht0, ↓reduceIte]
  constructor
  · exact div_nonneg (sum_nonneg fun s hs => (hx s (by simp at hs; omega)).1) htpos.le
  · rw [div_le_one htpos]
    calc ∑ s ∈ range t, x s ≤ ∑ _s ∈ range t, (1 : ℝ) :=
          sum_le_sum fun s hs => (hx s (by simp at hs; omega)).2
      _ = t := by simp

-- The step of the potential `m (1 - m)`: one day of the running mean costs at most a quarter of
-- `1 / T`, the change of the potential and a square over `T²`.
private theorem step_le {m y T : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hT : 0 < T) :
    (y - m) ^ 2 / T ≤ 1 / (4 * T) + ((m + (y - m) / T) * (1 - (m + (y - m) / T)) -
      m * (1 - m)) + (y - m) ^ 2 / T ^ 2 := by
  have key : 1 / (4 * T) + ((m + (y - m) / T) * (1 - (m + (y - m) / T)) - m * (1 - m)) +
      (y - m) ^ 2 / T ^ 2 - (y - m) ^ 2 / T = ((m - 1 / 2) ^ 2 + y * (1 - y)) / T := by
    field_simp
    ring
  have : 0 ≤ ((m - 1 / 2) ^ 2 + y * (1 - y)) / T := by
    have : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
    positivity
  linarith

-- The running mean after one more day.
private theorem runningMean_succ (c : ℝ) (x : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    runningMean c x (t + 1) =
      runningMean c x t + (x t - runningMean c x t) / ((t : ℝ) + 1) := by
  have ht0 : t ≠ 0 := by omega
  have htpos : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  simp only [runningMean, ht0, Nat.succ_ne_zero, ↓reduceIte, sum_range_succ]
  push_cast
  field_simp
  ring

-- The bound by the potential, summed over the days `1, …, n - 1`.
private theorem sum_step_le {x : ℕ → ℝ} (hx : ∀ t, x t ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Ico 1 n, (x t - runningMean (1 / 2) x t) ^ 2 / (t + 1) ≤
      (∑ t ∈ Ico 1 n, 1 / (4 * ((t : ℝ) + 1))) + (1 - 1 / n) +
        (runningMean (1 / 2) x n * (1 - runningMean (1 / 2) x n) - x 0 * (1 - x 0)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [runningMean]
  | succ n hn ih =>
    have hm := runningMean_mem_Icc (n := n + 1) (fun t _ => hx t) hn (by omega)
    have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep := step_le (m := runningMean (1 / 2) x n) (hx n) hT
    rw [← runningMean_succ (1 / 2) x hn] at hstep
    have hsq : (x n - runningMean (1 / 2) x n) ^ 2 ≤ 1 := by
      have h1 := hx n
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [hm.1, hm.2, h1.1, h1.2]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have htel : (x n - runningMean (1 / 2) x n) ^ 2 / ((n : ℝ) + 1) ^ 2 ≤
        (1 - 1 / ((n + 1 : ℕ) : ℝ)) - (1 - 1 / n) := by
      have e : (1 - 1 / ((n + 1 : ℕ) : ℝ)) - (1 - 1 / n) = 1 / (n * ((n : ℝ) + 1)) := by
        push_cast
        field_simp
        ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn]
    linarith

/-- **For $n \ge 1$ days and numbers $x_0, \dots, x_{n-1}$ in $[0, 1]$, the running mean, which
predicts $1/2$ on day $0$ and the mean of the earlier numbers afterwards, has regret at most
$\frac{1}{4} \log n + \frac{3}{2}$ against the best constant.**

The regret is the total squared error of the predictions minus the least total squared error
$\min_a \sum_{t<n} (x_t - a)^2$ of a constant, and $\log$ is the natural logarithm.

Source: derived here. The bound $1 + \log n$, which is larger for $n \ge 2$ and smaller for $n = 1$,
also follows from E. Hazan, *Introduction to Online Convex Optimization*, arXiv:1909.05207, Section
3.3, Theorem 3.3 (not read; unverified), in its form with days numbered from $0$, applied to the
losses $a \mapsto (x_t - a)^2$, which are $2$-strongly convex, and to the steps $1/(2(t+1))$:
gradient descent started at $1/2$ with these steps is the running mean. At the prediction $p_t$ on
day $t < n$, including $p_0 = 1/2$, the loss derivative is $2(p_t - x_t)$, at most $2$ in absolute
value. -/
theorem regret_runningMean_le {x : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ t < n, x t ∈ Set.Icc 0 1) :
    regret (runningMean (1 / 2) x) x n ≤ Real.log n / 4 + 3 / 2 := by
  -- The values after day `n - 1` do not enter: replace them by `0`.
  set x' : ℕ → ℝ := fun t => if t < n then x t else 0 with hx'def
  have hx' : ∀ t, x' t ∈ Set.Icc 0 1 := fun t => by
    simp only [hx'def]
    split_ifs with h
    · exact hx t h
    · exact ⟨le_rfl, zero_le_one⟩
  have hagree : ∀ t ≤ n, runningMean (1 / 2) x' t = runningMean (1 / 2) x t := fun t ht => by
    simp only [runningMean]
    split_ifs
    · rfl
    · congr 1
      exact sum_congr rfl fun s hs => by simp at hs; simp [hx'def, show s < n by omega]
  have hreg : regret (runningMean (1 / 2) x) x n = regret (runningMean (1 / 2) x') x' n := by
    rw [regret_runningMean _ _ hn, regret_runningMean _ _ hn]
    have h0 : x' 0 = x 0 := by simp [hx'def, show 0 < n by omega]
    rw [h0]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [mem_Ico] at ht
    rw [hagree t ht.2.le]
    simp [hx'def, ht.2]
  rw [hreg, regret_runningMean _ _ hn]
  have hsum := sum_step_le hx' hn
  have hharm : ∑ t ∈ Ico 1 n, 1 / (4 * ((t : ℝ) + 1)) ≤ Real.log n / 4 := by
    have h :=
      MathlibExt.Analysis.Convex.OnlineGradientDescentStronglyConvex.harmonic_sum_le_one_add_log
        n hn
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
    have e : ∑ t ∈ Ico 1 n, 1 / (4 * ((t : ℝ) + 1)) = (∑ t ∈ Ico 1 n, 1 / ((t : ℝ) + 1)) / 4 := by
      rw [sum_div]
      exact sum_congr rfl fun t _ => by field_simp
    rw [e]
    simp only [Nat.cast_zero, zero_add, div_one] at h
    linarith
  have hm := runningMean_mem_Icc (n := n) (fun t _ => hx' t) hn le_rfl
  have hpot : runningMean (1 / 2) x' n * (1 - runningMean (1 / 2) x' n) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (runningMean (1 / 2) x' n - 1 / 2)]
  have hfirst : (x' 0 - 1 / 2) ^ 2 - x' 0 * (1 - x' 0) ≤ 1 / 4 := by
    nlinarith [(hx' 0).1, (hx' 0).2]
  have hnn : 0 ≤ 1 / (n : ℝ) := by positivity
  linarith

end Deterministic

/-- **For a sequence $y_0, \dots, y_{n-1}$ of truth values, the numbers $x_t = 1$ if $y_t$ is true
and $x_t = 0$ if it is false, for $t < n$, and $x_t = 0$ for $t \ge n$.**

Source: introduced here. -/
def boolSeq {n : ℕ} (y : Fin n → Bool) (t : ℕ) : ℝ :=
  if h : t < n then (if y ⟨t, h⟩ then 1 else 0) else 0

/-- **For a natural number $a$ and a sequence $y_0, \dots, y_{n-1}$ of truth values, the weight
$w(y) = \prod_{t<n} q_t$ with $q_t = (a + k_t)/(2a + t)$ if $y_t$ is true and
$q_t = (a + t - k_t)/(2a + t)$ if it is false, where $k_t$ is the number of true values among
$y_0, \dots, y_{t-1}$.**

For $a \ge 1$ it is the probability that a Pólya urn that starts with $a$ balls of each of two
colours draws the colours $y_0, \dots, y_{n-1}$ in this order, each drawn ball being put back with
one more ball of its colour, true standing for one colour. For $a = 0$ and $n \ge 1$ every weight is
$0$.

Source: the probability of a sequence of draws of the urn of F. Eggenberger, G. Pólya, *Über die
Statistik verketteter Vorgänge*, Z. Angew. Math. Mech. 3 (1923), 279–289 (not read; unverified). -/
noncomputable def urnWeight (a : ℕ) : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 1
  | n + 1, y => urnWeight a n (Fin.init y) *
      ((if y (Fin.last n) then (a + ((∑ s, if Fin.init y s then 1 else 0 : ℕ) : ℝ))
        else (a + n - ((∑ s, if Fin.init y s then 1 else 0 : ℕ) : ℝ))) / (2 * a + n))

/-- **For natural numbers $a$ and $t$ and real numbers $z_0, \dots, z_{t-1}$, the forecast
$(a + z_0 + \dots + z_{t-1})/(2a + t)$.**

For numbers $z_s$ equal to $0$ or $1$ and $a \ge 1$, it is the probability that the urn that starts
with $a$ balls of each colour draws a one on day $t$ after the draws $z_0, \dots, z_{t-1}$.

Source: introduced here. -/
noncomputable def urnForecast (a t : ℕ) (z : Fin t → ℝ) : ℝ :=
  (a + ∑ s, z s) / (2 * a + t)

section Urn

-- The number of ones of a `0/1` sequence.
private def ones {t : ℕ} (z : Fin t → Bool) : ℕ := ∑ s, if z s then 1 else 0

-- The factor of one day in the weight of the urn.
private noncomputable def urnStep (a t : ℕ) (z : Fin t → Bool) (b : Bool) : ℝ :=
  (if b then (a + (ones z : ℝ)) else (a + t - (ones z : ℝ))) / (2 * a + t)

private theorem urnWeight_snoc (a n : ℕ) (z : Fin n → Bool) (b : Bool) :
    urnWeight a (n + 1) (Fin.snoc z b) = urnWeight a n z * urnStep a n z b := by
  rw [urnWeight, Fin.init_snoc, Fin.snoc_last]
  rfl

-- A sum over the sequences of length `n + 1`, by their first `n` values and the last one.
private theorem sum_fin_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ y, f y = ∑ z : Fin n → Bool, ∑ b : Bool, f (Fin.snoc z b) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem ones_snoc {n : ℕ} (z : Fin n → Bool) (b : Bool) :
    ones (Fin.snoc z b : Fin (n + 1) → Bool) = ones z + (if b then 1 else 0) := by
  simp only [ones, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem ones_le {n : ℕ} (z : Fin n → Bool) : ones z ≤ n := by
  calc ones z ≤ ∑ _s : Fin n, 1 := sum_le_sum fun s _ => by split_ifs <;> omega
    _ = n := by simp

private theorem sum_urnStep {a : ℕ} (ha : 1 ≤ a) (t : ℕ) (z : Fin t → Bool) :
    urnStep a t z true + urnStep a t z false = 1 := by
  have h : (0 : ℝ) < 2 * a + t := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  simp only [urnStep, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

private theorem urnStep_nonneg (a t : ℕ) (z : Fin t → Bool) (b : Bool) : 0 ≤ urnStep a t z b := by
  have hk : (ones z : ℝ) ≤ t := by exact_mod_cast ones_le z
  unfold urnStep
  apply div_nonneg
  · split_ifs
    · positivity
    · have : (0 : ℝ) ≤ a := by positivity
      linarith
  · positivity

private theorem urnWeight_nonneg (a : ℕ) : ∀ (n : ℕ) (y : Fin n → Bool), 0 ≤ urnWeight a n y
  | 0, _ => zero_le_one
  | n + 1, y => by
    rw [← Fin.snoc_init_self y, urnWeight_snoc]
    exact mul_nonneg (urnWeight_nonneg a n _) (urnStep_nonneg a n _ _)

private theorem sum_urnWeight {a : ℕ} (ha : 1 ≤ a) : ∀ n : ℕ, ∑ y, urnWeight a n y = 1
  | 0 => by simp [urnWeight]
  | n + 1 => by
    rw [sum_fin_succ, ← sum_urnWeight ha n]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_bool, urnWeight_snoc, urnWeight_snoc]
    linear_combination urnWeight a n z * sum_urnStep ha n z

private theorem boolSeq_snoc_of_lt {n : ℕ} (z : Fin n → Bool) (b : Bool) {s : ℕ} (hs : s < n) :
    boolSeq (Fin.snoc z b : Fin (n + 1) → Bool) s = boolSeq z s := by
  have hs' : s < n + 1 := by omega
  simp only [boolSeq, hs, hs', ↓reduceDIte]
  rw [show (⟨s, hs'⟩ : Fin (n + 1)) = Fin.castSucc ⟨s, hs⟩ from rfl, Fin.snoc_castSucc]

private theorem boolSeq_snoc_self {n : ℕ} (z : Fin n → Bool) (b : Bool) :
    boolSeq (Fin.snoc z b : Fin (n + 1) → Bool) n = if b then 1 else 0 := by
  simp only [boolSeq, lt_add_one, ↓reduceDIte]
  rw [show (⟨n, lt_add_one n⟩ : Fin (n + 1)) = Fin.last n from rfl, Fin.snoc_last]

private theorem boolSeq_coe {n : ℕ} (z : Fin n → Bool) (s : Fin n) :
    boolSeq z s = if z s then 1 else 0 := by
  simp [boolSeq]

private theorem sum_boolSeq {n : ℕ} (z : Fin n → Bool) :
    ∑ s ∈ range n, boolSeq z s = ones z := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [boolSeq_coe, ones]
  push_cast
  rfl

-- Sums over longer sequences of a function of the first `m` values.
private theorem sum_urnWeight_marginal {a : ℕ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n)
    (G : (ℕ → ℝ) → ℝ) (hG : ∀ u v : ℕ → ℝ, (∀ s < m, u s = v s) → G u = G v) :
    ∑ y : Fin n → Bool, urnWeight a n y * G (boolSeq y) =
      ∑ z : Fin m → Bool, urnWeight a m z * G (boolSeq z) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [sum_fin_succ, ← ih]
    refine sum_congr rfl fun z _ => ?_
    have hG' : ∀ b, G (boolSeq (Fin.snoc z b : Fin (n + 1) → Bool)) = G (boolSeq z) := fun b =>
      hG _ _ fun s hs => boolSeq_snoc_of_lt z b (by omega)
    rw [Fintype.sum_bool, urnWeight_snoc, urnWeight_snoc, hG', hG']
    linear_combination urnWeight a n z * G (boolSeq z) * sum_urnStep ha n z

-- The number of ones has, after `t` draws, the law of the urn's count of one colour minus `a`.
private theorem sum_urnWeight_count {a : ℕ} (ha : 1 ≤ a) (t : ℕ) (G : ℝ → ℝ) :
    ∑ z : Fin t → Bool, urnWeight a t z * G (ones z) =
      ∑ k ∈ range (a + t + 1), ProbabilityTheory.polyaUrnReal a a t k * G ((k : ℝ) - a) := by
  induction t generalizing G with
  | zero =>
    simp only [urnWeight, one_mul, add_zero,
      ProbabilityTheory.polyaUrnReal_zero, ite_mul, zero_mul, sum_ite_eq', mem_range,
      lt_add_one, ↓reduceIte, sub_self]
    simp [ones]
  | succ t ih =>
    have hT : (0 : ℝ) < 2 * a + t := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      positivity
    set H : ℝ → ℝ := fun j => (a + j) / (2 * a + t) * G (j + 1) +
      (a + t - j) / (2 * a + t) * G j with hH
    have hL : ∑ z : Fin (t + 1) → Bool, urnWeight a (t + 1) z * G (ones z) =
        ∑ z : Fin t → Bool, urnWeight a t z * H (ones z) := by
      rw [sum_fin_succ]
      refine sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_bool, urnWeight_snoc, urnWeight_snoc, ones_snoc, ones_snoc]
      simp only [urnStep, hH, ↓reduceIte, Bool.false_eq_true, add_zero]
      push_cast
      ring
    rw [hL, ih H]
    have hlast : ProbabilityTheory.polyaUrnReal a a t (a + t + 1) = 0 :=
      ProbabilityTheory.polyaUrnReal_eq_zero_of_lt (by omega)
    have h1 : ∑ k ∈ range (a + t + 1 + 1), ProbabilityTheory.polyaUrnReal a a t k *
        ((((a + a + t : ℕ) : ℝ) - k) / ((a + a + t : ℕ) : ℝ)) * G ((k : ℝ) - a) =
        ∑ k ∈ range (a + t + 1), ProbabilityTheory.polyaUrnReal a a t k *
        ((((a + a + t : ℕ) : ℝ) - k) / ((a + a + t : ℕ) : ℝ)) * G ((k : ℝ) - a) := by
      rw [sum_range_succ, hlast]
      simp
    have h2 : ∑ k ∈ range (a + t + 1 + 1), (if k = 0 then 0 else
        ProbabilityTheory.polyaUrnReal a a t (k - 1) * (((k : ℝ) - 1) / ((a + a + t : ℕ) : ℝ))) *
          G ((k : ℝ) - a) =
        ∑ k ∈ range (a + t + 1), ProbabilityTheory.polyaUrnReal a a t k *
          ((k : ℝ) / ((a + a + t : ℕ) : ℝ)) * G ((k : ℝ) - a + 1) := by
      rw [sum_range_succ']
      simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring_nf
    rw [show a + (t + 1) + 1 = a + t + 1 + 1 by omega]
    simp only [ProbabilityTheory.polyaUrnReal_succ, add_mul, sum_add_distrib]
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hH]
    push_cast
    have e1 : (a : ℝ) + ((k : ℝ) - a) = k := by ring
    rw [e1]
    ring_nf

-- The least mean cost of day `t` when `j` of the earlier numbers are ones.
private noncomputable def low (a t : ℕ) (j : ℝ) : ℝ :=
  (a + j) / (2 * a + t) * (1 - (a + j) / (2 * a + t)) / (t + 1) -
    t / (t + 1) * ((a + j) / (2 * a + t) - (if t = 0 then 0 else j / t)) ^ 2

-- The mean of `low` under the urn.
private noncomputable def dayBound (a t : ℕ) : ℝ :=
  if t = 0 then 1 / 4 else a / (2 * (2 * a + 1) * (2 * a + t))

private theorem sum_urnWeight_low {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    ∑ z : Fin t → Bool, urnWeight a t z * low a t (ones z) = dayBound a t := by
  rw [sum_urnWeight_count ha t (low a t)]
  have hsum := ProbabilityTheory.sum_polyaUrnReal (b := a) (w := a) (by omega) t
  have hmom := ProbabilityTheory.sum_mul_sub_mul_polyaUrnReal (b := a) (w := a) (by omega) t
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hT : (0 : ℝ) < 2 * a + t := by positivity
  push_cast at hmom
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have e : ∀ k ∈ range (a + 0 + 1), ProbabilityTheory.polyaUrnReal a a 0 k *
        low a 0 ((k : ℝ) - a) = 1 / (2 * a) ^ 2 *
          ((k : ℝ) * ((a : ℝ) + a + ((0 : ℕ) : ℝ) - k) * ProbabilityTheory.polyaUrnReal a a 0 k) :=
      fun k _ => by
        simp only [low, ↓reduceIte, CharP.cast_eq_zero]
        field_simp
        ring
    rw [sum_congr rfl e, ← mul_sum, hmom]
    simp only [dayBound, ↓reduceIte]
    push_cast
    field_simp
    ring
  · have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have ht0 : t ≠ 0 := ht.ne'
    set A : ℝ := (t + 4 * a ^ 2) / (t * (t + 1) * (2 * a + t) ^ 2)
    set C : ℝ := a ^ 2 / (t * (t + 1))
    have e : ∀ k ∈ range (a + t + 1), ProbabilityTheory.polyaUrnReal a a t k *
        low a t ((k : ℝ) - a) = A * ((k : ℝ) * ((a : ℝ) + a + t - k) *
          ProbabilityTheory.polyaUrnReal a a t k) - C * ProbabilityTheory.polyaUrnReal a a t k :=
      fun k _ => by
        simp only [low, ht0, ↓reduceIte, A, C]
        field_simp
        ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, hmom, hsum]
    simp only [dayBound, ht0, ↓reduceIte, A, C]
    field_simp
    ring

-- The cost of day `t` in the regret.
private noncomputable def dayCost (p x : ℕ → ℝ) (t : ℕ) : ℝ :=
  (x t - p t) ^ 2 - t / (t + 1) * (x t - runningMean 0 x t) ^ 2

private theorem dayCost_congr (F : (t : ℕ) → (Fin t → ℝ) → ℝ) {u v : ℕ → ℝ} {t : ℕ}
    (h : ∀ s < t + 1, u s = v s) : dayCost (forecast F u) u t = dayCost (forecast F v) v t := by
  have hF : forecast F u t = forecast F v t := by
    simp only [forecast]
    congr 1
    funext s
    exact h s (by omega)
  have hm : runningMean 0 u t = runningMean 0 v t := by
    simp only [runningMean]
    split_ifs
    · rfl
    · congr 1
      exact sum_congr rfl fun s hs => h s (by simp at hs; omega)
  simp only [dayCost, hF, hm, h t (by omega)]

-- The two possible values of day `t` averaged with the urn's factors.
private theorem inner_eq {a : ℕ} (ha : 1 ≤ a) (F : (t : ℕ) → (Fin t → ℝ) → ℝ) {t : ℕ}
    (z : Fin t → Bool) :
    urnStep a t z true * dayCost (forecast F (boolSeq (Fin.snoc z true : Fin (t + 1) → Bool)))
        (boolSeq (Fin.snoc z true : Fin (t + 1) → Bool)) t +
      urnStep a t z false * dayCost (forecast F (boolSeq (Fin.snoc z false : Fin (t + 1) → Bool)))
        (boolSeq (Fin.snoc z false : Fin (t + 1) → Bool)) t =
      low a t (ones z) + ((a + ones z) / (2 * a + t) - F t fun s => boolSeq z s) ^ 2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hT : (0 : ℝ) < 2 * a + t := by positivity
  have hf : ∀ b, forecast F (boolSeq (Fin.snoc z b : Fin (t + 1) → Bool)) t =
      F t fun s => boolSeq z s := fun b => by
    simp only [forecast]
    congr 1
    funext s
    exact boolSeq_snoc_of_lt z b s.isLt
  have hm : ∀ b, runningMean 0 (boolSeq (Fin.snoc z b : Fin (t + 1) → Bool)) t =
      if t = 0 then 0 else (ones z : ℝ) / t := fun b => by
    simp only [runningMean]
    split_ifs
    · rfl
    · rw [← sum_boolSeq]
      congr 1
      exact sum_congr rfl fun s hs => boolSeq_snoc_of_lt z b (by simpa using hs)
  simp only [dayCost, hf, hm, boolSeq_snoc_self, urnStep, low, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

-- The mean regret under the urn, day by day.
private theorem sum_urnWeight_regret {a : ℕ} (ha : 1 ≤ a) (F : (t : ℕ) → (Fin t → ℝ) → ℝ)
    (n : ℕ) :
    ∑ y : Fin n → Bool, urnWeight a n y * regret (forecast F (boolSeq y)) (boolSeq y) n =
      ∑ t ∈ range n, ∑ z : Fin t → Bool, urnWeight a t z *
        (low a t (ones z) + ((a + ones z) / (2 * a + t) - F t fun s => boolSeq z s) ^ 2) := by
  have hreg : ∀ y : Fin n → Bool, regret (forecast F (boolSeq y)) (boolSeq y) n =
      ∑ t ∈ range n, dayCost (forecast F (boolSeq y)) (boolSeq y) t := fun y =>
    (regret_spec _ _ n).2.2
  simp only [hreg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [sum_urnWeight_marginal ha (m := t + 1) (by omega)
    (fun u => dayCost (forecast F u) u t) (fun u v h => dayCost_congr F h), sum_fin_succ]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool, urnWeight_snoc, urnWeight_snoc, ← inner_eq ha F z]
  ring

private theorem sum_dayBound {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ range n, dayBound a t =
      (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hL : ∑ t ∈ range n, dayBound a t = 1 / 4 + ∑ t ∈ Ico 1 n, dayBound a t := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp [dayBound]
  have hR : ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a) =
      1 / (2 * a) + ∑ t ∈ Ico 1 n, 1 / ((t : ℝ) + 2 * a) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  have e : ∀ t ∈ Ico 1 n, dayBound a t = (a : ℝ) / (2 * (2 * a + 1)) * (1 / ((t : ℝ) + 2 * a)) :=
    fun t ht => by
      have : t ≠ 0 := by simp at ht; omega
      simp only [dayBound, this, ↓reduceIte]
      field_simp
      ring
  rw [hL, hR, sum_congr rfl e, ← mul_sum]
  field_simp
  ring

/-- **For a forecaster $F$ and natural numbers $a \ge 1$ and $n \ge 1$, the mean regret of $F$ over
$n$ colours drawn from a Pólya urn that starts with $a$ balls of each of two colours, read as
numbers $1$ and $0$, is at least $\frac{a}{2(2a+1)} \bigl(1 + \sum_{t<n} \frac{1}{t + 2a}\bigr)$,
and the forecaster that predicts $(a + k_t)/(2a + t)$ on day $t$, with $k_t$ the number of ones
before day $t$, attains this mean.**

On day $t$ a forecaster sees the numbers of the days before $t$ and predicts a real number. The urn
draws a ball, notes its colour and puts it back with one more ball of the same colour; after $k$
ones and $t - k$ zeros it draws a one with probability $(a + k)/(2a + t)$. Write $w(y)$ for the
probability of the sequence $y$ of $n$ colours and $R_F(y)$ for the regret of $F$ on the numbers of
$y$: the total squared error of its predictions minus the least total squared error of a constant.
Then:

1. $w(y) \ge 0$ for every sequence $y$;
2. $\sum_y w(y) = 1$;
3. $\frac{a}{2(2a+1)} \bigl(1 + \sum_{t<n} \frac{1}{t + 2a}\bigr) \le \sum_y w(y) R_F(y)$;
4. equality holds in item 3 for the forecaster that predicts $(a + k_t)/(2a + t)$ on day $t$.

The equality is for the mean over the urn, not for each sequence.

Source: derived here. -/
theorem urn_mean_regret (F : (t : ℕ) → (Fin t → ℝ) → ℝ) {a : ℕ} (ha : 1 ≤ a) {n : ℕ}
    (hn : 1 ≤ n) :
    (∀ y, 0 ≤ urnWeight a n y) ∧ ∑ y, urnWeight a n y = 1 ∧
    (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) ≤
      ∑ y, urnWeight a n y * regret (forecast F (boolSeq y)) (boolSeq y) n ∧
    ∑ y, urnWeight a n y * regret (forecast (urnForecast a) (boolSeq y)) (boolSeq y) n =
      (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) := by
  refine ⟨urnWeight_nonneg a n, sum_urnWeight ha n, ?_, ?_⟩
  · rw [sum_urnWeight_regret ha F n, ← sum_dayBound ha hn]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_urnWeight_low ha t]
    refine sum_le_sum fun z _ => ?_
    have := urnWeight_nonneg a t z
    nlinarith [sq_nonneg ((a + ones z) / (2 * a + t) - F t fun s => boolSeq z s)]
  · rw [sum_urnWeight_regret ha _ n, ← sum_dayBound ha hn]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_urnWeight_low ha t]
    refine sum_congr rfl fun z _ => ?_
    have hf : urnForecast a t (fun s => boolSeq z s) = (a + ones z) / (2 * a + t) := by
      simp only [urnForecast]
      congr 2
      rw [← sum_boolSeq, ← Fin.sum_univ_eq_sum_range]
    rw [hf, sub_self]
    ring

-- A sum of `1 / (t + u)` is at least the logarithm of the ratio of its end points.
private theorem log_le_sum_inv {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.log (n + u) - Real.log u ≤ ∑ t ∈ range n, 1 / ((t : ℝ) + u) := by
  have h := sum_range_sub (fun t : ℕ => Real.log ((t : ℝ) + u)) n
  simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  refine sum_le_sum fun t _ => ?_
  have htu : (0 : ℝ) < t + u := by positivity
  rw [← Real.log_div (by positivity) htu.ne']
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (t + 1 + u) / (t + u) by positivity)
  have e : ((t : ℝ) + 1 + u) / (t + u) - 1 = 1 / (t + u) := by field_simp; ring
  rw [show (t : ℝ) + 1 + u = t + 1 + u from rfl] at this
  linarith

/-- **Every forecaster has, for all natural numbers $a \ge 1$ and $n \ge 1$, a sequence of numbers
$0$ or $1$ on which its regret over $n$ days is at least
$\frac{a}{2(2a+1)} \bigl(1 + \sum_{t<n} \frac{1}{t + 2a}\bigr)$; and for every $c < 1/4$ and every
real $C$ there is a number $n \ge 1$ of days such that every forecaster has a sequence of numbers
$0$ or $1$ with regret over $n$ days greater than $c \log n + C$.**

A forecaster sees on day $t$ the numbers of the days before $t$ and predicts a real number; its
regret over $n$ days is its total squared error minus the least total squared error
$\min_a \sum_{t<n} (x_t - a)^2$ of a constant, and $\log$ is the natural logarithm. Then:

1. for every forecaster and all natural numbers $a \ge 1$ and $n \ge 1$, some sequence of numbers
   $0$ or $1$ gives regret at least $\frac{a}{2(2a+1)} \bigl(1 + \sum_{t<n} \frac{1}{t + 2a}\bigr)$;
2. for every $c < 1/4$ and every real $C$ there is $n \ge 1$ such that every forecaster has a
   sequence of numbers $0$ or $1$ with regret greater than $c \log n + C$.

Source: derived here. -/
theorem exists_regret_ge :
    (∀ (F : (t : ℕ) → (Fin t → ℝ) → ℝ) (a : ℕ), 1 ≤ a → ∀ n : ℕ, 1 ≤ n →
      ∃ x : ℕ → ℝ, (∀ t, x t = 0 ∨ x t = 1) ∧
        (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) ≤
          regret (forecast F x) x n) ∧
    ∀ c : ℝ, c < 1 / 4 → ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧ ∀ F : (t : ℕ) → (Fin t → ℝ) → ℝ,
      ∃ x : ℕ → ℝ, (∀ t, x t = 0 ∨ x t = 1) ∧ c * Real.log n + C < regret (forecast F x) x n := by
  have hex : ∀ (F : (t : ℕ) → (Fin t → ℝ) → ℝ) (a : ℕ), 1 ≤ a → ∀ n : ℕ, 1 ≤ n →
      ∃ x : ℕ → ℝ, (∀ t, x t = 0 ∨ x t = 1) ∧
        (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) ≤
          regret (forecast F x) x n := by
    intro F a ha n hn
    obtain ⟨hw0, hw1, hmean, -⟩ := urn_mean_regret F ha hn
    set L := (a : ℝ) / (2 * (2 * a + 1)) * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a))
    by_contra hcon
    push Not at hcon
    have hlt : ∀ y : Fin n → Bool, regret (forecast F (boolSeq y)) (boolSeq y) n < L := by
      intro y
      refine hcon (boolSeq y) fun t => ?_
      simp only [boolSeq]
      split_ifs <;> simp
    obtain ⟨y₀, -, hy₀⟩ : ∃ y ∈ (univ : Finset (Fin n → Bool)), 0 < urnWeight a n y := by
      by_contra h
      push Not at h
      have : ∑ y, urnWeight a n y ≤ 0 := sum_nonpos fun y hy => h y hy
      linarith
    have : ∑ y, urnWeight a n y * regret (forecast F (boolSeq y)) (boolSeq y) n <
        ∑ y, urnWeight a n y * L :=
      sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hlt y).le (hw0 y))
        ⟨y₀, mem_univ _, mul_lt_mul_of_pos_left (hlt y₀) hy₀⟩
    rw [← sum_mul, hw1, one_mul] at this
    linarith
  refine ⟨hex, fun c hc C => ?_⟩
  -- A number of balls `a` with `a / (2 (2 a + 1)) > c`.
  set a : ℕ := ⌈2 * c / (1 - 4 * c)⌉₊ + 1 with hadef
  have ha : 1 ≤ a := by omega
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hden : 0 < 1 - 4 * c := by linarith
  have hκ : c < (a : ℝ) / (2 * (2 * a + 1)) := by
    have h1 : 2 * c / (1 - 4 * c) < a := by
      rw [hadef]
      push_cast
      linarith [Nat.le_ceil (2 * c / (1 - 4 * c))]
    rw [div_lt_iff₀ hden] at h1
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set κ := (a : ℝ) / (2 * (2 * a + 1))
  have hκ0 : 0 ≤ κ := by positivity
  set B := (C + κ * Real.log (2 * a)) / (κ - c)
  set n : ℕ := ⌈Real.exp B⌉₊ + 1 with hndef
  have hn : 1 ≤ n := by omega
  have hlog : B < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    rw [hndef]
    push_cast
    linarith [Nat.le_ceil (Real.exp B)]
  refine ⟨n, hn, fun F => ?_⟩
  obtain ⟨x, hx, hle⟩ := hex F a ha n hn
  refine ⟨x, hx, lt_of_lt_of_le ?_ hle⟩
  have hsum := log_le_sum_inv (show (0 : ℝ) < 2 * a by positivity) n
  have hlogn : Real.log n ≤ Real.log (n + 2 * a) :=
    Real.log_le_log (by exact_mod_cast hn) (by linarith)
  have hB : C + κ * Real.log (2 * a) < (κ - c) * Real.log n := by
    rw [← div_lt_iff₀' (by linarith)]
    exact hlog
  have : κ * (Real.log n - Real.log (2 * a)) ≤ κ * (1 + ∑ t ∈ range n, 1 / ((t : ℝ) + 2 * a)) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ0
  nlinarith

end Urn

section Random

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The mean square of `W` is its variance plus the square of its mean.
private theorem integral_sq_eq {W : Ω → ℝ} (hW : MemLp W 2 P) (θ : ℝ) :
    ∫ ω, (W ω - θ) ^ 2 ∂P = Var[W; P] + (∫ ω, W ω ∂P - θ) ^ 2 := by
  exact MathlibExt.Probability.Statistics.EstimationRisk.meanSquaredError_eq_variance_add_sq_bias
    (μ := ⟨P, inferInstance⟩) (θ := θ) hW

-- The day-`t` number against the mean of the earlier ones, for uncorrelated numbers.
private theorem integral_sq_sub_mean {X : ℕ → Ω → ℝ} {n : ℕ} {μ σ2 : ℝ}
    (hX : ∀ t < n, MemLp (X t) 2 P) (hmean : ∀ t < n, P[X t] = μ)
    (hvar : ∀ t < n, Var[X t; P] = σ2)
    (hcov : ∀ s < n, ∀ t < n, s ≠ t → cov[X s, X t; P] = 0) {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t < n) :
    ∫ ω, (X t ω - (∑ s ∈ range t, X s ω) / t) ^ 2 ∂P = σ2 * (1 + 1 / t) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hXs : ∀ s ∈ range t, MemLp (X s) 2 P := fun s hs => hX s (by simp at hs; omega)
  set M : Ω → ℝ := fun ω => (t : ℝ)⁻¹ * ∑ s ∈ range t, X s ω with hMdef
  have hMm : MemLp M 2 P := (memLp_finsetSum (range t) hXs).const_mul _
  have hW : MemLp (fun ω => X t ω - M ω) 2 P := (hX t htn).sub hMm
  have e : ∀ ω, X t ω - (∑ s ∈ range t, X s ω) / t = X t ω - M ω := fun ω => by
    simp only [hMdef]
    field_simp
  simp_rw [e]
  have h := integral_sq_eq hW 0
  simp only [sub_zero] at h
  rw [h]
  have hint : ∫ ω, (X t ω - M ω) ∂P = 0 := by
    rw [integral_sub ((hX t htn).integrable one_le_two) (hMm.integrable one_le_two)]
    simp only [hMdef]
    rw [integral_const_mul, integral_finsetSum _ fun s hs => (hXs s hs).integrable one_le_two]
    rw [sum_congr rfl fun s hs => hmean s (by simp at hs; omega), sum_const, card_range,
      nsmul_eq_mul, hmean t htn]
    field_simp
    ring
  have hcovM : cov[X t, M; P] = 0 := by
    simp only [hMdef]
    rw [covariance_const_mul_right, covariance_fun_sum_right' hXs (hX t htn)]
    rw [sum_eq_zero fun s hs => hcov t htn s (by simp at hs; omega) (by simp at hs; omega)]
    simp
  have hvarM : Var[M; P] = σ2 / t := by
    simp only [hMdef]
    rw [variance_const_mul, variance_fun_sum' hXs]
    have hdiag : ∀ s ∈ range t, ∑ r ∈ range t, cov[X s, X r; P] = σ2 := fun s hs => by
      rw [sum_eq_single s (fun r _ hrs => hcov s (by simp at hs; omega) r (by simp at *; omega)
        (Ne.symm hrs)) (fun h => absurd hs h), covariance_self (hXs s hs).aemeasurable,
        hvar s (by simp at hs; omega)]
    rw [sum_congr rfl hdiag, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [hint, variance_fun_sub (hX t htn) hMm, hcovM, hvarM, hvar t htn]
  field_simp
  ring

/-- **For $n \ge 1$ days and square-integrable random numbers $X_0, \dots, X_{n-1}$ that are
uncorrelated and have one mean $\mu$ and one variance $\sigma^2$, the running mean, which predicts
$c$ on day $0$ and the mean of the earlier numbers afterwards, has mean regret
$(\mu - c)^2 + \sigma^2 + \sigma^2 \sum_{k=1}^{n-1} 1/k$ against the best constant.**

The numbers are defined on one probability space, and uncorrelated means that the covariance of
$X_s$ and $X_t$ is $0$ for $s \ne t$; independent numbers with one law and a finite variance are an
example. On each outcome the regret is the total squared error of the predictions minus the least
total squared error $\min_a \sum_{t<n} (X_t - a)^2$ of a constant; the mean is over the outcomes.

Source: derived here, except that for $n = 1$, where the mean regret is $E(X_0 - c)^2 = \sigma^2 +
(\mu - c)^2$, the statement is the decomposition of a mean squared error into variance and squared
bias: G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, equation (7.3.1)
(not read; unverified). -/
theorem integral_regret_runningMean {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 1 ≤ n) {μ σ2 : ℝ} (c : ℝ)
    (hX : ∀ t < n, MemLp (X t) 2 P) (hmean : ∀ t < n, P[X t] = μ)
    (hvar : ∀ t < n, Var[X t; P] = σ2)
    (hcov : ∀ s < n, ∀ t < n, s ≠ t → cov[X s, X t; P] = 0) :
    ∫ ω, regret (runningMean c fun t => X t ω) (fun t => X t ω) n ∂P =
      (μ - c) ^ 2 + σ2 + σ2 * ∑ k ∈ Ico 1 n, 1 / (k : ℝ) := by
  have hpath : ∀ ω, regret (runningMean c fun t => X t ω) (fun t => X t ω) n =
      (X 0 ω - c) ^ 2 + ∑ t ∈ Ico 1 n, (X t ω - (∑ s ∈ range t, X s ω) / t) ^ 2 / (t + 1) :=
    fun ω => by
      rw [regret_runningMean _ _ hn]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have : t ≠ 0 := by simp at ht; omega
      simp [runningMean, this]
  rw [show (fun ω => regret (runningMean c fun t => X t ω) (fun t => X t ω) n) = fun ω =>
      (X 0 ω - c) ^ 2 + ∑ t ∈ Ico 1 n, (X t ω - (∑ s ∈ range t, X s ω) / t) ^ 2 / (t + 1)
    from funext hpath]
  have hX0 : MemLp (X 0) 2 P := hX 0 (by omega)
  have hW : ∀ t ∈ Ico 1 n, MemLp (fun ω => X t ω - (∑ s ∈ range t, X s ω) / t) 2 P :=
    fun t ht => by
      have hXs : ∀ s ∈ range t, MemLp (X s) 2 P := fun s hs => hX s (by simp at hs ht; omega)
      have := (hX t (by simp at ht; omega)).sub ((memLp_finsetSum (range t) hXs).const_mul
        (t : ℝ)⁻¹)
      convert this using 2 with ω
      simp only [Pi.sub_apply]
      rw [div_eq_inv_mul]
  have hint0 : Integrable (fun ω => (X 0 ω - c) ^ 2) P := (hX0.sub (memLp_const c)).integrable_sq
  have hintt : ∀ t ∈ Ico 1 n,
      Integrable (fun ω => (X t ω - (∑ s ∈ range t, X s ω) / t) ^ 2 / (t + 1)) P :=
    fun t ht => (hW t ht).integrable_sq.div_const _
  rw [integral_add hint0 (integrable_finsetSum _ hintt), integral_finsetSum _ hintt]
  have h0 := integral_sq_eq hX0 c
  rw [h0, hvar 0 (by omega), hmean 0 (by omega)]
  have hterm : ∀ t ∈ Ico 1 n,
      ∫ ω, (X t ω - (∑ s ∈ range t, X s ω) / t) ^ 2 / (t + 1) ∂P = σ2 * (1 / t) := fun t ht => by
    rw [mem_Ico] at ht
    rw [integral_div, integral_sq_sub_mean hX hmean hvar hcov ht.1 ht.2]
    have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  ring

end Random

end Cslib.MachineLearning.RunningMeanForecast
