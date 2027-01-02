/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Probability.Combinatorics.FairRandomSubset
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
import Mathlib.Probability.Independence.Integration

/-!
# Order of the scores when the judge drifts

A judge scores two answers $A$ and $B$, each $n \ge 1$ times, at the times
$t = 0, 1, \dots, 2n - 1$, while its scale may change gradually or at once: a person tires, or a
model that judges is replaced by a new version. In which order should the $2n$ scores be asked,
so that the drift is not taken for a difference between the two answers?

The answer scored at the time $t$ is $y_t \in \{A, B\}$, its sign is $s_t = 1$ if $y_t = A$
and $s_t = -1$ if $y_t = B$, and the score at the time $t$ is $X_t = m(y_t) + d_t + \varepsilon_t$,
where $m(A), m(B)$ are the baseline mean scores and $d_t$ is a fixed shift common to both
answers; the drift is held fixed when orders are compared. The noises $\varepsilon_t$ are square
integrable, of mean $0$ and variance $\sigma^2$, and pairwise uncorrelated. When $n$ of the times
give $A$, the estimate $D = \frac1n \sum_{t < 2n} s_t X_t$ is the mean score of $A$ minus the mean
score of $B$; it estimates $\Delta = m(A) - m(B)$. The estimate applied to the drift alone,
$b = \frac1n \sum_{t < 2n} s_t d_t$, is the drift contribution of the order; for a fixed order with
$n \ge 1$ scores of each answer it is the bias $\mathbb E D - \Delta$. Division by $0$ gives $0$,
so the estimate and the drift contribution are $0$ for $n = 0$; this does not mean that the order
is unbiased.

* `differenceEstimate`: the estimate $\frac1n \sum_{t < 2n} s_t x_t$ of an order for scores
  $x_t$, with the sign $1$ for $A$ and $-1$ for $B$.
* `driftingScores`: the scores $m(y_t) + d_t + e_t$.
* `blockOrder`, `alternatingOrder`, `mirroredOrder`: the orders that score all of $A$ first,
  $A\,B\,A\,B \dots$ and $A\,B\,B\,A\,A\,B\,B\,A \dots$.
* `coinOrder`: the order in pairs set by $n$ coins, $A$ first in the pair $i$ when the coin
  $i$ shows $1$.
* `fixed_order`: for $n \ge 1$ and a fixed order with $n$ scores of each answer, the drift adds
  $b$ to the mean of the estimate, $\mathbb E D = \Delta + b$, and
  $\operatorname{Var} D = 2\sigma^2/n$, for noises that are square integrable, of mean $0$ and
  variance $\sigma^2$, and pairwise uncorrelated.
* `three_orders`: under a linear drift $d_t = a + \delta t$ each of the three orders gives $A$ at
  exactly $n$ of the times; the block order has the drift contribution $-n\delta$, the
  alternating order $-\delta$ for $n \ge 1$, and the mirrored order $0$ for $n$ even and
  $-\delta/n$ for $n$ odd.
* `pair_orders`: for an order with one score of each answer in each pair of times $2i$, $2i + 1$,
  $i < n$, the drift contribution, for $n \ge 1$ the bias, is
  $\frac1n \sum_{i < n} s_{2i} (d_{2i} - d_{2i+1})$; in absolute value it is at most the total
  variation of the drift divided by $n$, and at most $\eta$ for $n \ge 1$ when consecutive drifts
  differ by at most $\eta$.
* `total_variation_bound`: no order with $n$ scores of each answer has a drift contribution larger
  in absolute value than the total variation $\sum_{t < 2n - 1} |d_{t+1} - d_t|$ of the drift, and
  for $n \ge 1$ the order that scores all of $A$ first reaches it for a jump in the middle.
* `coin_in_every_pair`: for $n \ge 1$, $n$ independent fair coins that choose the order inside the
  pairs and are independent of the whole family of noises, and noises as above, the mean over coins
  and noises together is $\mathbb E D = \Delta$ for every drift, and $\operatorname{Var} D =
  2\sigma^2/n + \frac1{n^2} \sum_{i < n} (d_{2i} - d_{2i+1})^2$.

**Reading.** Scoring all of $A$ first is dangerous: a linear drift of $\delta$ per score then
appears as a difference $-n\delta$, $n$ times the step, and a single jump $J$ of the scale in the
middle as a difference $-J$, the whole jump. With the scores asked in pairs the bias is, in absolute
value, at most the mean size of the change of the drift inside a pair. Under a linear drift and for
$n$ even the mirrored order $A\,B\,B\,A \dots$ removes it (for $n$ odd the last pair $A\,B$ leaves
the bias $-\delta/n$), but not under every drift: for $n = 2$ and $d_t = t^2$ its bias is $2$. For
$n \ge 1$ and noises as above, independent fair coins, one in each pair and independent of all the
noises, remove the bias on average for every drift, and their price is the additional variance
$\frac1{n^2} \sum_{i < n} (d_{2i} - d_{2i+1})^2$. Suppose that the scale changes once, by a shift
$J$ common to both answers, between the times $n - 1$ and $n$, $n \ge 1$. The order that scores all
of $A$ first has the bias $-J$. If $n$ is even, the change falls between two pairs: every order in
pairs has the bias $0$, and such coins add no variance.

Drifts that depend on the answers or on earlier scores, carry-over from one score to the next,
tests and p-values are not claimed.

## References

* J. Neyman, *On the application of probability theory to agricultural experiments* (1923);
  translated by D. M. Dabrowska and T. P. Speed, Statistical Science 5(4) (1990), 465–472 (not
  read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.DriftingScores

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.RandomSubset
open BooleanCube
open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype (sum_rademacher_sq_real)

/-- **The difference estimate of an order.** For $n \ge 0$, an order $y_0, y_1, \dots$ of the
answers $A$ and $B$ and real scores $x_0, x_1, \dots$, the estimate is
$\frac1n \sum_{t < 2n} s_t x_t$, where $s_t = 1$ if $y_t = A$ and $s_t = -1$ if $y_t = B$; it
is $0$ for $n = 0$ (division by $0$ gives $0$). When $n \ge 1$ and exactly $n$ of the times
$t < 2n$ give $A$, it is the mean score of $A$ minus the mean score of $B$. Applied to the
drift alone it is the drift contribution of the order.

Source: introduced here. -/
noncomputable def differenceEstimate (n : ℕ) (y : ℕ → Bool) (x : ℕ → ℝ) : ℝ :=
  (∑ t ∈ range (2 * n), cubeVal (y t) * x t) / n

/-- **The scores of a drifting judge.** For the means $m(A), m(B)$ of the two answers, an order
$y_0, y_1, \dots$, a drift $d_0, d_1, \dots$ and noises $e_0, e_1, \dots$, the score at the time
$t$ is $m(y_t) + d_t + e_t$.

Source: introduced here. -/
def driftingScores (m : Bool → ℝ) (y : ℕ → Bool) (d e : ℕ → ℝ) (t : ℕ) : ℝ :=
  m (y t) + d t + e t

/-- **All of $A$ first.** For $n \ge 0$, the order that scores $A$ at the times $t < n$
and $B$ at the times $t \ge n$.

Source: introduced here. -/
def blockOrder (n t : ℕ) : Bool := decide (t < n)

/-- **The alternating order.** The order that scores $A$ at the even times and $B$ at the odd
times: $A\,B\,A\,B \dots$.

Source: introduced here. -/
def alternatingOrder (t : ℕ) : Bool := decide (t % 2 = 0)

/-- **Mirrored pairs.** The order that scores $A$ at the times $t$ with $t \equiv 0$ or
$t \equiv 3 \pmod 4$ and $B$ at the other times: $A\,B\,B\,A\,A\,B\,B\,A \dots$.

Source: introduced here. -/
def mirroredOrder (t : ℕ) : Bool := decide (t % 4 = 0 ∨ t % 4 = 3)

/-- **An order in pairs set by coins.** For $n \ge 0$ and bits $c_0, \dots, c_{n-1}$, in the
pair $i < n$ the answer $A$ is scored at the time $2i$ and $B$ at the time $2i + 1$ when
$c_i = 1$ (true), and the other way round when $c_i = 0$ (false). The times $t \ge 2n$, which
the estimate does not use, give $A$.

Source: introduced here. -/
def coinOrder {n : ℕ} (c : Fin n → Bool) (t : ℕ) : Bool :=
  if h : t / 2 < n then decide (t % 2 = 0) == c ⟨t / 2, h⟩ else true

-- A sum over the first `2n` times is a sum over the `n` pairs of consecutive times.
private theorem sum_pairs {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ t ∈ range (2 * n), f t = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

-- The number of times of an order, as a sum.
private theorem card_eq_sum (N : ℕ) (y : ℕ → Bool) :
    (#{t ∈ range N | y t} : ℝ) = ∑ t ∈ range N, if y t then (1 : ℝ) else 0 := by
  rw [natCast_card_filter]

-- The signed sum of the means is `n` times their difference for an order with `n` times of
-- each answer.
private theorem sum_sign_mean {n : ℕ} {y : ℕ → Bool} (hy : #{t ∈ range (2 * n) | y t} = n)
    (m : Bool → ℝ) :
    ∑ t ∈ range (2 * n), cubeVal (y t) * m (y t) = n * (m true - m false) := by
  have e : ∀ t, cubeVal (y t) * m (y t) =
      (if y t then (1 : ℝ) else 0) * (m true + m false) - m false := by
    intro t
    cases y t <;> simp [cubeVal]
  have hc := card_eq_sum (2 * n) y
  rw [hy] at hc
  simp only [e, sum_sub_distrib, ← sum_mul, ← hc, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

-- The signs of an order with `n` times of each answer sum to zero, and their partial sums are
-- at most `n` in absolute value.
private theorem partial_signs {n : ℕ} {y : ℕ → Bool} (hy : #{t ∈ range (2 * n) | y t} = n) :
    ∑ t ∈ range (2 * n), cubeVal (y t) = 0 ∧
    ∀ k ≤ 2 * n, |∑ t ∈ range k, cubeVal (y t)| ≤ n := by
  have e : ∀ k, ∑ t ∈ range k, cubeVal (y t) =
      2 * (#{t ∈ range k | y t} : ℝ) - k := by
    intro k
    rw [card_eq_sum, mul_sum]
    rw [show (k : ℝ) = ∑ _t ∈ range k, (1 : ℝ) by simp, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    cases y t <;> norm_num [cubeVal]
  refine ⟨by rw [e, hy]; push_cast; ring, fun k hk => ?_⟩
  have h1 : #{t ∈ range k | y t} ≤ n := by
    rw [← hy]
    exact card_le_card (filter_subset_filter _ (range_subset_range.2 hk))
  have h2 : k - #{t ∈ range k | y t} ≤ n := by
    have := card_filter_add_card_filter_not (s := range k) (fun t => y t = true)
    have h3 := card_filter_add_card_filter_not (s := range (2 * n)) (fun t => y t = true)
    have h4 : #{t ∈ range k | ¬ y t = true} ≤ #{t ∈ range (2 * n) | ¬ y t = true} :=
      card_le_card (filter_subset_filter _ (range_subset_range.2 hk))
    simp only [card_range] at this h3
    omega
  have hk' : #{t ∈ range k | y t} ≤ k := by
    simpa using card_filter_le (range k) (fun t => y t = true)
  rw [e, abs_le]
  have h1' : (#{t ∈ range k | y t} : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (k : ℝ) - #{t ∈ range k | y t} ≤ n := by
    have : ((k - #{t ∈ range k | y t} : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    rwa [Nat.cast_sub hk'] at this
  have hA0 : (0 : ℝ) ≤ #{t ∈ range k | y t} := Nat.cast_nonneg _
  have hAk : (#{t ∈ range k | y t} : ℝ) ≤ k := by exact_mod_cast hk'
  constructor <;> linarith

-- For an order with `n ≥ 1` times of each answer, the estimate is the difference of the means,
-- plus the drift contribution, plus a signed mean of the noises.
private theorem estimate_split {n : ℕ} (hn : 1 ≤ n) {y : ℕ → Bool}
    (hy : #{t ∈ range (2 * n) | y t} = n) (m : Bool → ℝ) (d e : ℕ → ℝ) :
    differenceEstimate n y (driftingScores m y d e) = m true - m false +
      differenceEstimate n y d + ∑ t ∈ range (2 * n), cubeVal (y t) / n * e t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e1 : ∑ t ∈ range (2 * n), cubeVal (y t) * driftingScores m y d e t =
      ∑ t ∈ range (2 * n), cubeVal (y t) * m (y t) +
        ∑ t ∈ range (2 * n), cubeVal (y t) * d t +
        ∑ t ∈ range (2 * n), cubeVal (y t) * e t := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by simp only [driftingScores]; ring
  rw [differenceEstimate, e1, sum_sign_mean hy, differenceEstimate]
  rw [show ∑ t ∈ range (2 * n), cubeVal (y t) / n * e t =
    (∑ t ∈ range (2 * n), cubeVal (y t) * e t) / n by
      rw [sum_div]; exact sum_congr rfl fun t _ => by ring]
  field_simp

-- A combination of noises of mean `0` and variance `σ²`, uncorrelated, is square integrable,
-- has the mean `0` and the variance `σ²` times the sum of the squares of the coefficients.
private theorem noise_facts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {ε : ℕ → Ω → ℝ} {σ : ℝ}
    (h2 : ∀ t < N, MemLp (ε t) 2 μ) (h0 : ∀ t < N, ∫ ω, ε t ω ∂μ = 0)
    (hcov : ∀ j < N, ∀ k < N, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then σ ^ 2 else 0)
    (a : ℕ → ℝ) :
    MemLp (fun ω => ∑ t ∈ range N, a t * ε t ω) 2 μ ∧
    ∫ ω, ∑ t ∈ range N, a t * ε t ω ∂μ = 0 ∧
    Var[fun ω => ∑ t ∈ range N, a t * ε t ω; μ] = σ ^ 2 * ∑ t ∈ range N, a t ^ 2 := by
  have hm : ∀ t ∈ range N, MemLp (fun ω => a t * ε t ω) 2 μ :=
    fun t ht => (h2 t (mem_range.1 ht)).const_mul _
  have hi : ∀ t ∈ range N, Integrable (fun ω => a t * ε t ω) μ :=
    fun t ht => (hm t ht).integrable (by norm_num)
  refine ⟨memLp_finsetSum _ hm, ?_, ?_⟩
  · rw [integral_finsetSum _ hi]
    exact sum_eq_zero fun t ht => by rw [integral_const_mul, h0 t (mem_range.1 ht), mul_zero]
  · rw [variance_fun_sum' hm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hc : ∀ k ∈ range N, cov[fun ω => a j * ε j ω, fun ω => a k * ε k ω; μ] =
        a j * a k * (if j = k then σ ^ 2 else 0) := by
      intro k hk
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_eq_sub (h2 j (mem_range.1 hj)) (h2 k (mem_range.1 hk))]
      simp only [Pi.mul_apply]
      rw [hcov j (mem_range.1 hj) k (mem_range.1 hk), h0 j (mem_range.1 hj),
        h0 k (mem_range.1 hk)]
      ring
    rw [sum_congr rfl hc]
    simp only [mul_ite, mul_zero, sum_ite_eq, hj, ite_true]
    ring

/-- **For $n \ge 1$ and a fixed order with $n$ scores of each answer, the drift adds
$\frac1n \sum_{t<2n} s_t d_t$ to the mean of the estimate, and the variance is $2\sigma^2/n$, for
noises that are square integrable, of mean $0$ and variance $\sigma^2$, and pairwise
uncorrelated.** Let $n \ge 1$, let
$y_0, y_1, \dots$ be a fixed order of the answers $A$ and $B$ such that exactly $n$ of the
times $t < 2n$ give $A$, let $s_t = 1$ if $y_t = A$ and $s_t = -1$ if $y_t = B$, and let
$m(A), m(B)$ and $d_0, d_1, \dots$ be real numbers. Let $\varepsilon_0, \varepsilon_1, \dots$ be
real random variables on a probability space such that, for all $t, j, k < 2n$, $\varepsilon_t$
is square integrable, $\mathbb E \varepsilon_t = 0$, and $\mathbb E[\varepsilon_j \varepsilon_k]$
is $\sigma^2$ if $j = k$ and $0$ otherwise. For the scores
$X_t = m(y_t) + d_t + \varepsilon_t$ and the estimate $D = \frac1n \sum_{t < 2n} s_t X_t$,
$$\mathbb E D = m(A) - m(B) + \frac1n \sum_{t < 2n} s_t d_t, \qquad
\operatorname{Var} D = \frac{2\sigma^2}{n}.$$

Source: derived here. -/
theorem fixed_order {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {y : ℕ → Bool} (hy : #{t ∈ range (2 * n) | y t} = n)
    (m : Bool → ℝ) (d : ℕ → ℝ) {ε : ℕ → Ω → ℝ} {σ : ℝ}
    (h2 : ∀ t < 2 * n, MemLp (ε t) 2 μ) (h0 : ∀ t < 2 * n, ∫ ω, ε t ω ∂μ = 0)
    (hcov : ∀ j < 2 * n, ∀ k < 2 * n, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then σ ^ 2 else 0) :
    ∫ ω, differenceEstimate n y (driftingScores m y d fun t => ε t ω) ∂μ =
      m true - m false + differenceEstimate n y d ∧
    Var[fun ω => differenceEstimate n y (driftingScores m y d fun t => ε t ω); μ] =
      2 * σ ^ 2 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨hL, hE, hS⟩ := noise_facts h2 h0 hcov (fun t => cubeVal (y t) / n)
  have hsplit := fun ω => estimate_split hn hy m d (fun t => ε t ω)
  simp only [hsplit]
  set K := m true - m false + differenceEstimate n y d
  have hint : ∫ ω, K + ∑ t ∈ range (2 * n), cubeVal (y t) / n * ε t ω ∂μ = K := by
    rw [integral_add (integrable_const K) (hL.integrable (by norm_num)), hE]
    simp
  refine ⟨hint, ?_⟩
  have hcomm : (fun ω => K + ∑ t ∈ range (2 * n), cubeVal (y t) / n * ε t ω) =
      fun ω => (∑ t ∈ range (2 * n), cubeVal (y t) / n * ε t ω) + K :=
    funext fun ω => add_comm _ _
  rw [hcomm, variance_add_const hL.aestronglyMeasurable K, hS]
  have : ∑ t ∈ range (2 * n), (cubeVal (y t) / n) ^ 2 = 2 * n / n ^ 2 := by
    have e : ∀ t, (cubeVal (y t) / n) ^ 2 = 1 / n ^ 2 := by
      intro t
      rw [div_pow, ← sq_abs, abs_cubeVal, one_pow]
    simp only [e, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  field_simp

-- In the mirrored order the two times of a pair give different answers.
private theorem mirrored_pair (i : ℕ) : mirroredOrder (2 * i + 1) = !mirroredOrder (2 * i) := by
  by_cases h : i % 2 = 0
  · have h1 : mirroredOrder (2 * i) = true := by simp [mirroredOrder]; omega
    have h2 : mirroredOrder (2 * i + 1) = false := by simp [mirroredOrder]; omega
    rw [h1, h2]; rfl
  · have h1 : mirroredOrder (2 * i) = false := by simp [mirroredOrder]; omega
    have h2 : mirroredOrder (2 * i + 1) = true := by simp [mirroredOrder]; omega
    rw [h1, h2]; rfl

-- The signs of the first times of the pairs of the mirrored order sum to `0` or `1`.
private theorem sum_mirrored_signs (n : ℕ) :
    ∑ i ∈ range n, cubeVal (mirroredOrder (2 * i)) = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd n with h | h
    · have h1 : mirroredOrder (2 * n) = true := by
        obtain ⟨k, rfl⟩ := h; simp [mirroredOrder]; omega
      have h2 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      simp [h, h1, h2, cubeVal]
    · have h1 : mirroredOrder (2 * n) = false := by
        obtain ⟨k, rfl⟩ := h; simp [mirroredOrder]; omega
      have h0 : ¬ Even n := Nat.not_even_iff_odd.2 h
      have h2 : Even (n + 1) := by rw [Nat.even_add_one]; exact h0
      simp [h0, h1, h2, cubeVal]

/-- **Under a linear drift the block order has the drift contribution $-n\delta$, the
alternating order $-\delta$ for $n \ge 1$, and the mirrored order $0$ for $n$ even and $-\delta/n$
for $n$ odd.** Let $n \ge 0$, let $a, \delta \in \mathbb R$ and $d_t = a + \delta t$ for every
$t$. For an order $y_0, y_1, \dots$ of the answers $A$ and $B$ let $s_t = 1$ if $y_t = A$ and
$s_t = -1$ if $y_t = B$, and let its drift contribution be $b = \frac1n \sum_{t < 2n} s_t d_t$,
which is $0$ for $n = 0$; each order below gives $A$ at exactly $n$ of the times $t < 2n$, so for
$n \ge 1$ its drift contribution is its bias.

1. The block order, $A$ at the times $t < n$ and $B$ at the times $t \ge n$, gives $A$ at
   exactly $n$ of the times $t < 2n$, and $b = -n\delta$.
2. The alternating order, $A$ at the even times and $B$ at the odd times, gives $A$ at exactly
   $n$ of the times $t < 2n$, and $b = -\delta$ if $n \ge 1$.
3. The mirrored order, $A$ at the times $t \equiv 0$ or $3 \pmod 4$ and $B$ at the other times,
   gives $A$ at exactly $n$ of the times $t < 2n$, and $b = 0$ if $n$ is even and $b = -\delta/n$
   if $n$ is odd.

Source: derived here. -/
theorem three_orders (n : ℕ) (a δ : ℝ) :
    (#{t ∈ range (2 * n) | blockOrder n t} = n ∧
      differenceEstimate n (blockOrder n) (fun t => a + δ * t) = -(n * δ)) ∧
    (#{t ∈ range (2 * n) | alternatingOrder t} = n ∧
      (1 ≤ n → differenceEstimate n alternatingOrder (fun t => a + δ * t) = -δ)) ∧
    (#{t ∈ range (2 * n) | mirroredOrder t} = n ∧
      differenceEstimate n mirroredOrder (fun t => a + δ * t) =
        if Even n then 0 else -δ / n) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun hn => ?_⟩, ?_, ?_⟩
  · rw [show (range (2 * n)).filter (fun t => blockOrder n t = true) = range n by
      ext t; simp [blockOrder]; omega]
    simp
  · rw [differenceEstimate, show 2 * n = n + n by ring, sum_range_add]
    have e1 : ∀ x ∈ range n, cubeVal (blockOrder n x) * (a + δ * x) = a + δ * x := by
      intro x hx
      simp [blockOrder, cubeVal, mem_range.1 hx]
    have e2 : ∀ x ∈ range n, cubeVal (blockOrder n (n + x)) * (a + δ * ↑(n + x)) =
        -(a + δ * x) - δ * n := by
      intro x _
      simp [blockOrder, cubeVal]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_sub_distrib, sum_neg_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
      ring
  · have := card_eq_sum (2 * n) alternatingOrder
    rw [sum_pairs] at this
    have e : ∀ i ∈ range n, ((if alternatingOrder (2 * i) then (1 : ℝ) else 0) +
        if alternatingOrder (2 * i + 1) then (1 : ℝ) else 0) = 1 := by
      intro i _
      simp [alternatingOrder]
    rw [sum_congr rfl e] at this
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  · rw [differenceEstimate, sum_pairs]
    have e : ∀ i ∈ range n, cubeVal (alternatingOrder (2 * i)) * (a + δ * ↑(2 * i)) +
        cubeVal (alternatingOrder (2 * i + 1)) * (a + δ * ↑(2 * i + 1)) = -δ := by
      intro i _
      have h0 : alternatingOrder (2 * i) = true := by simp [alternatingOrder]
      have h1 : alternatingOrder (2 * i + 1) = false := by simp [alternatingOrder]
      rw [h0, h1]
      simp [cubeVal]
      ring
    rw [sum_congr rfl e]
    simp only [sum_const, card_range, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  · have := card_eq_sum (2 * n) mirroredOrder
    rw [sum_pairs] at this
    have e : ∀ i ∈ range n, ((if mirroredOrder (2 * i) then (1 : ℝ) else 0) +
        if mirroredOrder (2 * i + 1) then (1 : ℝ) else 0) = 1 := by
      intro i _
      rw [mirrored_pair i]
      cases mirroredOrder (2 * i) <;> simp
    rw [sum_congr rfl e] at this
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  · rw [differenceEstimate, sum_pairs]
    have e : ∀ i ∈ range n, cubeVal (mirroredOrder (2 * i)) * (a + δ * ↑(2 * i)) +
        cubeVal (mirroredOrder (2 * i + 1)) * (a + δ * ↑(2 * i + 1)) =
          cubeVal (mirroredOrder (2 * i)) * (-δ) := by
      intro i _
      rw [mirrored_pair i, cubeVal_not]
      push_cast
      ring
    rw [sum_congr rfl e, ← sum_mul, sum_mirrored_signs]
    split_ifs <;> simp [neg_div]

/-- **For an order with one score of each answer in each pair of times $2i$, $2i + 1$, the
drift contribution is a signed mean of the changes of the drift inside the pairs.** Let
$n \ge 0$, let $y_0, y_1, \dots$ be an order of the answers $A$ and $B$ with
$y_{2i+1} \ne y_{2i}$ for every $i < n$, let $s_t = 1$ if $y_t = A$ and $s_t = -1$ if $y_t = B$, let
$d_0, d_1, \dots$ be real numbers, and let the drift contribution be
$b = \frac1n \sum_{t < 2n} s_t d_t$, which is $0$ for $n = 0$; for $n \ge 1$ it is the bias of
the order.

1. Exactly $n$ of the times $t < 2n$ give $A$.
2. $b = \frac1n \sum_{i < n} s_{2i} (d_{2i} - d_{2i+1})$.
3. $|b| \le \frac1n \sum_{i < n} |d_{2i+1} - d_{2i}|$.
4. $\sum_{i < n} |d_{2i+1} - d_{2i}| \le \sum_{t < 2n - 1} |d_{t+1} - d_t|$, the total
   variation of the drift on the times $0, \dots, 2n - 1$ (both sums are empty for $n = 0$).
5. If $n \ge 1$, $\eta \in \mathbb R$ and $|d_{t+1} - d_t| \le \eta$ whenever $t + 1 < 2n$, then
   $|b| \le \eta$.

Source: derived here. -/
theorem pair_orders {n : ℕ} {y : ℕ → Bool} (hy : ∀ i < n, y (2 * i + 1) = !y (2 * i))
    (d : ℕ → ℝ) :
    #{t ∈ range (2 * n) | y t} = n ∧
    differenceEstimate n y d =
      (∑ i ∈ range n, cubeVal (y (2 * i)) * (d (2 * i) - d (2 * i + 1))) / n ∧
    |differenceEstimate n y d| ≤ (∑ i ∈ range n, |d (2 * i + 1) - d (2 * i)|) / n ∧
    ∑ i ∈ range n, |d (2 * i + 1) - d (2 * i)| ≤ ∑ t ∈ range (2 * n - 1), |d (t + 1) - d t| ∧
    (1 ≤ n → ∀ η, (∀ t, t + 1 < 2 * n → |d (t + 1) - d t| ≤ η) →
      |differenceEstimate n y d| ≤ η) := by
  have hbias : differenceEstimate n y d =
      (∑ i ∈ range n, cubeVal (y (2 * i)) * (d (2 * i) - d (2 * i + 1))) / n := by
    rw [differenceEstimate, sum_pairs]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [hy i (mem_range.1 hi), cubeVal_not]
    ring
  have habs : |differenceEstimate n y d| ≤ (∑ i ∈ range n, |d (2 * i + 1) - d (2 * i)|) / n := by
    rw [hbias, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
      (Nat.cast_nonneg _)
    refine sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_cubeVal, one_mul, abs_sub_comm]
  refine ⟨?_, hbias, habs, ?_, fun hn η hη => habs.trans ?_⟩
  · have := card_eq_sum (2 * n) y
    rw [sum_pairs] at this
    have e : ∀ i ∈ range n, ((if y (2 * i) then (1 : ℝ) else 0) +
        if y (2 * i + 1) then (1 : ℝ) else 0) = 1 := by
      intro i hi
      rw [hy i (mem_range.1 hi)]
      cases y (2 * i) <;> simp
    rw [sum_congr rfl e] at this
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  · have himg : ∑ i ∈ range n, |d (2 * i + 1) - d (2 * i)| =
        ∑ t ∈ (range n).image (fun i => 2 * i), |d (t + 1) - d t| := by
      rw [sum_image fun a _ b _ h => by omega]
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    have := mem_range.1 hi
    exact mem_range.2 (by omega)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    calc ∑ i ∈ range n, |d (2 * i + 1) - d (2 * i)| ≤ ∑ _i ∈ range n, η :=
          sum_le_sum fun i hi => hη (2 * i) (by have := mem_range.1 hi; omega)
      _ = η * n := by simp [mul_comm]

/-- **No order with $n$ scores of each answer has a drift contribution larger in absolute value than
the total variation of the drift, and for $n \ge 1$ the order that scores all of $A$ first reaches
it for a jump in the middle.** Let $n \ge 0$, and for real numbers $d_0, d_1, \dots$ let $V(d) =
\sum_{t < 2n - 1} |d_{t+1} - d_t|$, an empty sum for $n = 0$. For an order $y_0, y_1, \dots$ of the
answers $A$ and $B$ let $s_t = 1$ if $y_t = A$ and $s_t = -1$ if $y_t = B$, and let its drift
contribution be $b = \frac1n \sum_{t < 2n} s_t d_t$, which is $0$ for $n = 0$; for $n \ge 1$ and an
order with $n$ scores of each answer it is the bias of the order.

1. For every order that gives $A$ at exactly $n$ of the times $t < 2n$, and all real
   $d_0, d_1, \dots$, $|b| \le V(d)$.
2. If $n \ge 1$ and $J \in \mathbb R$, the drift with $d_t = 0$ for $t < n$ and $d_t = J$ for
   $t \ge n$ has $V(d) = |J|$, and the order with $A$ at the times $t < n$ and $B$ at the times
   $t \ge n$ has the drift contribution $b = -J$.

Source: derived here. -/
theorem total_variation_bound {n : ℕ} :
    (∀ y : ℕ → Bool, #{t ∈ range (2 * n) | y t} = n → ∀ d : ℕ → ℝ,
      |differenceEstimate n y d| ≤ ∑ t ∈ range (2 * n - 1), |d (t + 1) - d t|) ∧
    (1 ≤ n → ∀ J : ℝ,
      differenceEstimate n (blockOrder n) (fun t => if n ≤ t then J else 0) = -J ∧
      ∑ t ∈ range (2 * n - 1),
        |(if n ≤ t + 1 then J else 0) - (if n ≤ t then J else 0)| = |J|) := by
  refine ⟨fun y hy d => ?_, fun hn J => ⟨?_, ?_⟩⟩
  · obtain ⟨h0, hle⟩ := partial_signs hy
    have hTV : 0 ≤ ∑ t ∈ range (2 * n - 1), |d (t + 1) - d t| :=
      sum_nonneg fun _ _ => abs_nonneg _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [differenceEstimate, hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hparts := sum_range_by_parts d (fun t => cubeVal (y t)) (2 * n)
    simp only [smul_eq_mul, h0, mul_zero, zero_sub] at hparts
    have hsum : ∑ t ∈ range (2 * n), cubeVal (y t) * d t =
        -∑ i ∈ range (2 * n - 1), (d (i + 1) - d i) *
          ∑ t ∈ range (i + 1), cubeVal (y t) := by
      rw [← hparts]
      exact sum_congr rfl fun t _ => mul_comm _ _
    rw [differenceEstimate, hsum, abs_div, abs_neg, Nat.abs_cast, div_le_iff₀ hn']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hle (i + 1) (by have := mem_range.1 hi; omega))
      (abs_nonneg _)
  · rw [differenceEstimate, show 2 * n = n + n by ring, sum_range_add]
    have e1 : ∀ x ∈ range n, cubeVal (blockOrder n x) * (if n ≤ x then J else 0) = 0 := by
      intro x hx
      have := mem_range.1 hx
      simp [blockOrder, cubeVal, this, show ¬ n ≤ x by omega]
    have e2 : ∀ x ∈ range n, cubeVal (blockOrder n (n + x)) *
        (if n ≤ n + x then J else 0) = -J := by
      intro x _
      simp [blockOrder, cubeVal]
    rw [sum_congr rfl e1, sum_congr rfl e2]
    simp only [sum_const_zero, sum_const, card_range, nsmul_eq_mul, zero_add]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  · rw [sum_eq_single (n - 1)]
    · have h1 : n ≤ n - 1 + 1 := by omega
      have h2 : ¬ n ≤ n - 1 := by omega
      simp [h1, h2]
    · intro t _ ht
      have : (n ≤ t + 1 ↔ n ≤ t) := by omega
      by_cases h : n ≤ t
      · simp [h, this.2 h]
      · simp [h, show ¬ n ≤ t + 1 from fun h' => h (this.1 h')]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

-- The coin order at the first time of the pair `i`.
private theorem coinOrder_even {n : ℕ} (c : Fin n → Bool) {i : ℕ} (hi : i < n) :
    coinOrder c (2 * i) = c ⟨i, hi⟩ := by
  have h : 2 * i / 2 < n := by omega
  have e : (⟨2 * i / 2, h⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (by simp)
  simp only [coinOrder, h, ↓reduceDIte, e]
  simp

-- The coin order at the second time of the pair `i`.
private theorem coinOrder_odd {n : ℕ} (c : Fin n → Bool) {i : ℕ} (hi : i < n) :
    coinOrder c (2 * i + 1) = !c ⟨i, hi⟩ := by
  have h : (2 * i + 1) / 2 < n := by omega
  have e : (⟨(2 * i + 1) / 2, h⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
  have h2 : ¬ (2 * i + 1) % 2 = 0 := by omega
  simp only [coinOrder, h, ↓reduceDIte, e, h2, decide_false]
  cases c ⟨i, hi⟩ <;> rfl

-- The drift contribution of a coin order is a signed sum over the coins.
private theorem coin_bias {n : ℕ} (c : Fin n → Bool) (d : ℕ → ℝ) :
    differenceEstimate n (coinOrder c) d =
      (∑ i : Fin n, cubeVal (c i) * (d (2 * i) - d (2 * i + 1))) / n := by
  have hy : ∀ i < n, coinOrder c (2 * i + 1) = !coinOrder c (2 * i) := fun i hi => by
    rw [coinOrder_odd c hi, coinOrder_even c hi]
  rw [(pair_orders hy d).2.1]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => cubeVal (coinOrder c (2 * i)) *
    (d (2 * i) - d (2 * i + 1))) n]
  exact sum_congr rfl fun i _ => by rw [coinOrder_even c i.2]

-- The coin of an outcome has the probability `1/2^n`, and it is independent of the noises.
private theorem indep_coin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {c : Ω → Fin n → Bool} (hc : HasLaw c (fairLaw (Fin n)) μ)
    {ε : ℕ → Ω → ℝ} (hind : IndepFun c (fun ω t => ε t ω) μ) (b : Fin n → Bool)
    {ψ : (ℕ → ℝ) → ℝ} (hψ : Measurable ψ)
    (hψε : AEStronglyMeasurable (fun ω => ψ (fun t => ε t ω)) μ) :
    ∫ ω, (if c ω = b then (1 : ℝ) else 0) * ψ (fun t => ε t ω) ∂μ =
      1 / 2 ^ n * ∫ ω, ψ (fun t => ε t ω) ∂μ := by
  have hφ : Measurable (fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0) :=
    measurable_of_countable _
  have hi : IndepFun ((fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0) ∘ c)
      (ψ ∘ fun ω t => ε t ω) μ := hind.comp hφ hψ
  have hφc : AEStronglyMeasurable
      ((fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0) ∘ c) μ :=
    (hφ.comp_aemeasurable hc.aemeasurable).aestronglyMeasurable
  have := IndepFun.integral_fun_mul_eq_mul_integral hi hφc hψε
  simp only [Function.comp_apply] at this
  rw [this]
  congr 1
  have h1 := hc.integral_comp (f := fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0)
    hφ.aestronglyMeasurable
  simp only [Function.comp_def] at h1
  rw [h1, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [fairLaw_eq_uniformOn, Measure.real, uniformOn_univ]
  simp

/-- **For $n \ge 1$, independent fair coins that choose the order inside each pair and are
independent of all the noises, and noises that are square integrable, of mean $0$ and variance
$\sigma^2$, and pairwise uncorrelated, the estimate is unbiased for every drift, with the
variance $2\sigma^2/n + \frac1{n^2} \sum_{i < n} (d_{2i} - d_{2i+1})^2$.** Let $n \ge 1$ and let
$m(A), m(B)$ and $d_0, d_1, \dots$ be real numbers. On a probability space let
$c = (c_0, \dots, c_{n-1})$ be uniform on $\{0, 1\}^n$, that is, $n$ independent fair coins,
and let $\varepsilon_0, \varepsilon_1, \dots$ be real random variables such that $c$ is
independent of the whole family $(\varepsilon_t)_{t \ge 0}$ and, for all $t, j, k < 2n$,
$\varepsilon_t$ is square integrable, $\mathbb E \varepsilon_t = 0$, and
$\mathbb E[\varepsilon_j \varepsilon_k]$ is $\sigma^2$ if $j = k$ and $0$ otherwise. The answers
scored are $y_{2i} = A$ and $y_{2i+1} = B$ if $c_i = 1$, and $y_{2i} = B$ and $y_{2i+1} = A$ if
$c_i = 0$, for every $i < n$; let $s_t = 1$ if $y_t = A$ and $s_t = -1$ if $y_t = B$. For the
scores $X_t = m(y_t) + d_t + \varepsilon_t$ and the estimate $D = \frac1n \sum_{t < 2n} s_t X_t$,
the mean and the variance over the coins and the noises together are
$$\mathbb E D = m(A) - m(B), \qquad \operatorname{Var} D = \frac{2\sigma^2}{n} +
\frac1{n^2} \sum_{i < n} (d_{2i} - d_{2i+1})^2.$$

Source: for $n = 1$ and $\sigma = 0$ the statement is a case of the mean and the variance of a
difference of means under complete randomization, for two units of which one is treated: J. Neyman,
*On the application of probability theory to agricultural experiments* (1923); translated by D. M.
Dabrowska and T. P. Speed, Statistical Science 5(4) (1990), 465–472 (not read; unverified). Derived
here: the cases $n \ge 2$ or $\sigma \ne 0$, where the assignment is randomized inside pairs of
times and the noises are added, with their proofs. -/
theorem coin_in_every_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) (m : Bool → ℝ) (d : ℕ → ℝ)
    {c : Ω → Fin n → Bool} (hc : HasLaw c (fairLaw (Fin n)) μ) {ε : ℕ → Ω → ℝ}
    (hind : IndepFun c (fun ω t => ε t ω) μ) {σ : ℝ}
    (h2 : ∀ t < 2 * n, MemLp (ε t) 2 μ) (h0 : ∀ t < 2 * n, ∫ ω, ε t ω ∂μ = 0)
    (hcov : ∀ j < 2 * n, ∀ k < 2 * n, ∫ ω, ε j ω * ε k ω ∂μ = if j = k then σ ^ 2 else 0) :
    ∫ ω, differenceEstimate n (coinOrder (c ω))
        (driftingScores m (coinOrder (c ω)) d fun t => ε t ω) ∂μ = m true - m false ∧
    Var[fun ω => differenceEstimate n (coinOrder (c ω))
        (driftingScores m (coinOrder (c ω)) d fun t => ε t ω); μ] =
      2 * σ ^ 2 / n + (∑ i ∈ range n, (d (2 * i) - d (2 * i + 1)) ^ 2) / n ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set Δ := m true - m false
  -- the coefficients of the noises and the drift contribution of each coin outcome
  let a : (Fin n → Bool) → ℕ → ℝ := fun b t => cubeVal (coinOrder b t) / n
  let B : (Fin n → Bool) → ℝ := fun b => differenceEstimate n (coinOrder b) d
  let ψ : (Fin n → Bool) → (ℕ → ℝ) → ℝ := fun b v => Δ + B b + ∑ t ∈ range (2 * n), a b t * v t
  have hψm : ∀ b, Measurable (ψ b) := fun b => by
    have h1 : Measurable (fun v : ℕ → ℝ => ∑ t ∈ range (2 * n), a b t * v t) :=
      Finset.measurable_sum _ fun t _ => (measurable_pi_apply t).const_mul _
    exact measurable_const.add h1
  have hcount : ∀ b : Fin n → Bool, #{t ∈ range (2 * n) | coinOrder b t} = n := fun b =>
    (pair_orders (fun i hi => by rw [coinOrder_odd b hi, coinOrder_even b hi]) d).1
  have hD : ∀ b ω, differenceEstimate n (coinOrder b)
      (driftingScores m (coinOrder b) d fun t => ε t ω) = ψ b (fun t => ε t ω) := fun b ω =>
    estimate_split hn (hcount b) m d _
  have hF := fun b => noise_facts h2 h0 hcov (a b)
  -- the estimate is the estimate of the coin outcome that occurs
  have hsum : ∀ (F : (Fin n → Bool) → ℝ → ℝ) ω,
      F (c ω) (ψ (c ω) fun t => ε t ω) =
        ∑ b, (if c ω = b then (1 : ℝ) else 0) * F b (ψ b fun t => ε t ω) := by
    intro F ω
    rw [Fintype.sum_eq_single (c ω) fun b hb => by simp [Ne.symm hb]]
    simp
  have hψa : ∀ b, AEStronglyMeasurable (fun ω => ψ b fun t => ε t ω) μ := fun b =>
    aestronglyMeasurable_const.add (hF b).1.aestronglyMeasurable
  have hψi : ∀ b, Integrable (fun ω => ψ b fun t => ε t ω) μ := fun b =>
    (integrable_const _).add ((hF b).1.integrable (by norm_num))
  have hint : ∀ (F : (Fin n → Bool) → ℝ → ℝ), (∀ b, Measurable (F b)) →
      (∀ b, Integrable (fun ω => F b (ψ b fun t => ε t ω)) μ) →
      ∫ ω, F (c ω) (ψ (c ω) fun t => ε t ω) ∂μ =
        ∑ b, 1 / 2 ^ n * ∫ ω, F b (ψ b fun t => ε t ω) ∂μ := by
    intro F hFm hFi
    simp only [hsum F]
    have hI : ∀ b, Integrable (fun ω => (if c ω = b then (1 : ℝ) else 0) *
        F b (ψ b fun t => ε t ω)) μ := by
      intro b
      have hφ : Measurable (fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0) :=
        measurable_of_countable _
      refine (hFi b).bdd_mul (c := 1)
        (hφ.comp_aemeasurable hc.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      by_cases h : c ω = b <;> simp [h]
    rw [integral_finsetSum _ fun b _ => hI b]
    refine sum_congr rfl fun b _ => ?_
    exact indep_coin hc hind b ((hFm b).comp (hψm b))
      (((hFm b).comp_aemeasurable (hψa b).aemeasurable).aestronglyMeasurable)
  have hfun : (fun ω => differenceEstimate n (coinOrder (c ω))
      (driftingScores m (coinOrder (c ω)) d fun t => ε t ω)) =
        fun ω => ψ (c ω) fun t => ε t ω := funext fun ω => hD (c ω) ω
  -- the drift contributions average to zero over the coins, and their squares average to the
  -- sum of the squared changes inside the pairs divided by `n²`
  set α : Fin n → ℝ := fun i => d (2 * i) - d (2 * i + 1)
  have hB : ∀ b, B b = (∑ i, cubeVal (b i) * α i) / n := fun b => coin_bias b d
  have hB0 : ∑ b, B b = 0 := by
    simp only [hB, ← sum_div]
    rw [sum_comm]
    simp only [← sum_mul]
    rw [sum_eq_zero fun i _ => by
      have h := sum_cubeChi_eq_ite (n := n) {i}
      simp only [cubeChi_singleton, singleton_ne_empty, ↓reduceIte] at h
      rw [h, zero_mul]]
    simp
  have hB2 : ∑ b, B b ^ 2 = 2 ^ n * (∑ i, α i ^ 2) / n ^ 2 := by
    have e : ∀ b : Fin n → Bool, ∑ i, cubeVal (b i) * α i = ∑ i, (if b i then α i else -α i) :=
      fun b => sum_congr rfl fun i _ => by cases b i <;> simp [cubeVal]
    simp only [hB, div_pow, ← sum_div, e, sum_rademacher_sq_real]
  -- each outcome of the coins is a fixed order
  have hψL : ∀ b, MemLp (fun ω => ψ b fun t => ε t ω) 2 μ := fun b =>
    (memLp_const _).add (hF b).1
  have hpsi : ∀ b, ∫ ω, ψ b (fun t => ε t ω) ∂μ = Δ + B b := fun b => by
    have h := (fixed_order hn (hcount b) m d h2 h0 hcov).1
    simp only [hD] at h
    exact h
  have hvar : ∀ b, Var[fun ω => ψ b (fun t => ε t ω); μ] = 2 * σ ^ 2 / n := fun b => by
    have h := (fixed_order hn (hcount b) m d h2 h0 hcov).2
    simp only [hD] at h
    exact h
  have hL2 : ∀ b, MemLp (fun ω => ψ b (fun t => ε t ω) - Δ) 2 μ := fun b =>
    (hψL b).sub (memLp_const Δ)
  have hsq : ∀ b, ∫ ω, (ψ b (fun t => ε t ω) - Δ) ^ 2 ∂μ = B b ^ 2 + 2 * σ ^ 2 / n := by
    intro b
    have hv := variance_eq_sub (hL2 b)
    rw [variance_sub_const (hψa b) Δ, hvar b, integral_sub (hψi b) (integrable_const Δ),
      hpsi b] at hv
    simp only [Pi.pow_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at hv
    have e : Δ + B b - Δ = B b := by ring
    rw [e] at hv
    linarith
  have hmean : ∫ ω, ψ (c ω) (fun t => ε t ω) ∂μ = Δ := by
    have := hint (fun _ x => x) (fun _ => measurable_id) hψi
    rw [this]
    simp only [hpsi, ← mul_sum, sum_add_distrib, hB0, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, add_zero]
    push_cast
    field_simp
  refine ⟨hfun ▸ hmean, ?_⟩
  rw [hfun]
  have hae : AEMeasurable (fun ω => ψ (c ω) fun t => ε t ω) μ := by
    rw [show (fun ω => ψ (c ω) fun t => ε t ω) = fun ω => ∑ b, (if c ω = b then (1 : ℝ) else 0) *
      ψ b (fun t => ε t ω) from funext fun ω => hsum (fun _ x => x) ω]
    exact Finset.aemeasurable_fun_sum _ fun b _ =>
      ((measurable_of_countable
        (fun x : Fin n → Bool => if x = b then (1 : ℝ) else 0)).comp_aemeasurable
          hc.aemeasurable).mul (hψa b).aemeasurable
  rw [variance_eq_integral hae, hmean]
  have := hint (fun _ x => (x - Δ) ^ 2) (fun _ => (measurable_id.sub measurable_const).pow_const 2)
    fun b => (hL2 b).integrable_sq
  rw [this]
  simp only [hsq, ← mul_sum, sum_add_distrib, hB2, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have hα : ∑ i, α i ^ 2 = ∑ i ∈ range n, (d (2 * i) - d (2 * i + 1)) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i => (d (2 * i) - d (2 * i + 1)) ^ 2) n
  rw [hα]
  push_cast
  field_simp
  ring

end MathlibExt.Probability.Statistics.DriftingScores
