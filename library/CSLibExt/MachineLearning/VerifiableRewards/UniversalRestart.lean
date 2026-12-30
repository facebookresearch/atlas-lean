/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.RestartAfterCutoff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import CSLibExt.Algorithms.Lean.Random.DecisionAmplification

/-!
# Restarting without knowing how long an attempt takes

An attempt at a problem ends with a right answer after $T$ tokens, or never does ($T = \infty$);
$p_t \ge 0$ is the probability that it ends after exactly $t \ge 1$ tokens, and $F(L) = \sum_{t \le
L} p_t \le 1$ for every $L$. An attempt can be stopped after a number of tokens, its cutoff, and a
new independent attempt started. The law of $T$ is not known, so the following schedule is used. In
the phase $n = 0, 1, 2, \dots$, for each $i = 0, \dots, n$, it makes $2^{n - i}$ attempts with the
cutoff $2^i$; a phase uses at most $(n + 1) 2^n$ tokens. Let $Q_n$ be the probability that all the
attempts of the phases before $n$ fail. Charging every attempt of a phase that is reached its full
cutoff gives the cost by phases $\sum_n Q_n (n + 1) 2^n$.

## Results

* `universal_restart`: for every cutoff $L$ with $F(L) > 0$, and $c = L / F(L)$, the series
  $\sum_n Q_n (n + 1) 2^n$ converges and its sum, the cost by phases, is at most
  $8 c\, (13 + 3 \log_2 c)$. The constants are simple, not sharp.

## Implementation notes

The law of $T$ is given by `p : ℕ → ℝ`, of which only the values at `t ≥ 1` are used. `cdf p L`
is $F(L)$, `phaseFail p k` is the probability that every attempt of the phase $k$ fails,
`reachPhase p n` is $Q_n$, and `phaseCost p n` is $Q_n (n + 1) 2^n$.

Proof ideas. Take $L \le 2^i < 2L$ and $1 / F(L) \le 2^r < 2 / F(L)$, and $N = i + r$, so that
$2^N < 4c$. For $n \ge i$ the phase $n$ makes $2^{n - i}$ attempts with a cutoff at least $L$, so
$Q_{n+1} \le (1 - F(L))^{2^{n - i}}$, and $(1 - F(L))^{2^r} \le e^{-1} \le 1/2$. Hence
$Q_{N + 1 + s} \le 2^{-2^s} \le 4^{-s}$, the phases after $N$ cost at most $2^{N+1} (2N + 6)$ and
those up to $N$ at most $2^{N+1} (N + 1)$.

## References

* M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information
  Processing Letters 47, 1993 (not read; unverified): a universal sequence of cutoffs for restarts,
  whose mean running time is within a logarithmic factor of the best fixed cutoff.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.UniversalRestart

open Finset

/-! ### Definitions -/

/-- **Probability that an attempt ends within a cutoff.** Let $p_1, p_2, \dots$ be real numbers,
$p_t$ standing for the probability that an attempt ends with a right answer after exactly $t$
tokens. For $L \in \mathbb{N}$, $F(L) = \sum_{t = 1}^{L} p_t$, which is $0$ for $L = 0$; when the
$p_t$ are such probabilities, it is the probability that an attempt ends with a right answer within
$L$ tokens.

Source: `RestartAfterCutoff.cdf`. -/
abbrev cdf := RestartAfterCutoff.cdf

/-- **Probability that a phase of the restart schedule fails.** Let $p_1, p_2, \dots$ be real
numbers, $p_t$ standing for the probability that an attempt ends with a right answer after exactly
$t$ tokens, and $F(L) = \sum_{t = 1}^{L} p_t$. For $k \in \mathbb{N}$, the number $\prod_{i = 0}^{k}
\bigl(1 - F(2^i)\bigr)^{2^{k - i}}$; when $p_t \ge 0$, $F \le 1$ and the attempts are independent,
it is the probability that every attempt of the phase $k$ fails, the phase making $2^{k - i}$
attempts with the cutoff $2^i$ for $i = 0, \dots, k$.

Source: introduced here. -/
def phaseFail (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ range (k + 1), (1 - cdf p (2 ^ i)) ^ 2 ^ (k - i)

/-- **Probability of reaching a phase of the restart schedule.** Let $p_1, p_2, \dots$ be real
numbers, $p_t$ standing for the probability that an attempt ends with a right answer after exactly
$t$ tokens, and $F(L) = \sum_{t = 1}^{L} p_t$. For $n \in \mathbb{N}$, $Q_n = \prod_{k < n} \prod_{i
\le k} \bigl(1 - F(2^i)\bigr)^{2^{k - i}}$, with $Q_0 = 1$. When $p_t \ge 0$, $F \le 1$ and the
attempts are independent, $Q_n$ is the probability that every attempt of the phases $0, \dots, n -
1$ fails, the phase $k$ making $2^{k - i}$ attempts with the cutoff $2^i$ for $i = 0, \dots, k$.

Source: introduced here. -/
def reachPhase (p : ℕ → ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, phaseFail p k

/-- **Cost of a phase of the restart schedule.** Let $p_1, p_2, \dots$ be real numbers, $p_t$
standing for the probability that an attempt ends with a right answer after exactly $t$ tokens, and
$F(L) = \sum_{t = 1}^{L} p_t$. With $Q_n = \prod_{k < n} \prod_{i \le k} \bigl(1 -
F(2^i)\bigr)^{2^{k - i}}$, the cost of the phase $n$ is $Q_n\, (n + 1)\, 2^n$. When $p_t \ge 0$, $F
\le 1$, the attempts are independent and the phase $k$ makes $2^{k - i}$ attempts with the cutoff
$2^i$ for $i = 0, \dots, k$, $Q_n$ is the probability of reaching the phase $n$ and $(n + 1)\, 2^n$
is the number of tokens of all its attempts, each charged its full cutoff.

Source: introduced here. -/
def phaseCost (p : ℕ → ℝ) (n : ℕ) : ℝ := reachPhase p n * ((n + 1) * 2 ^ n)

/-! ### The phases -/

variable {p : ℕ → ℝ}

private lemma cdf_mono (hp : ∀ t, 1 ≤ t → 0 ≤ p t) {a b : ℕ} (h : a ≤ b) : cdf p a ≤ cdf p b :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) fun t ht _ =>
    hp t (mem_Icc.1 ht).1

private lemma cdf_nonneg (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (L : ℕ) : 0 ≤ cdf p L :=
  sum_nonneg fun t ht => hp t (mem_Icc.1 ht).1

private lemma phaseFail_nonneg (hmass : ∀ L, cdf p L ≤ 1) (k : ℕ) : 0 ≤ phaseFail p k :=
  prod_nonneg fun i _ => pow_nonneg (by linarith [hmass (2 ^ i)]) _

private lemma phaseFail_le_one (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1)
    (k : ℕ) : phaseFail p k ≤ 1 :=
  prod_le_one₀ (fun i _ => pow_nonneg (by linarith [hmass (2 ^ i)]) _) fun i _ =>
    pow_le_one₀ (by linarith [hmass (2 ^ i)]) (by linarith [cdf_nonneg hp (2 ^ i)])

private lemma reachPhase_nonneg (hmass : ∀ L, cdf p L ≤ 1) (n : ℕ) : 0 ≤ reachPhase p n :=
  prod_nonneg fun k _ => phaseFail_nonneg hmass k

private lemma reachPhase_le_one (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1)
    (n : ℕ) : reachPhase p n ≤ 1 :=
  prod_le_one₀ (fun k _ => phaseFail_nonneg hmass k) fun k _ => phaseFail_le_one hp hmass k

-- A phase `n ≥ i` makes `2^(n - i)` attempts with the cutoff `2^i ≥ L`.
private lemma reachPhase_succ_le (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1)
    {L i n : ℕ} (hL : L ≤ 2 ^ i) (hin : i ≤ n) :
    reachPhase p (n + 1) ≤ (1 - cdf p L) ^ 2 ^ (n - i) := by
  have hfac : ∀ j, 0 ≤ (1 - cdf p (2 ^ j)) ^ 2 ^ (n - j) := fun j =>
    pow_nonneg (by linarith [hmass (2 ^ j)]) _
  have h1 : phaseFail p n ≤ (1 - cdf p (2 ^ i)) ^ 2 ^ (n - i) := by
    rw [phaseFail, ← mul_prod_erase _ _ (mem_range.2 (by omega : i < n + 1))]
    have : ∏ j ∈ (range (n + 1)).erase i, (1 - cdf p (2 ^ j)) ^ 2 ^ (n - j) ≤ 1 :=
      prod_le_one₀ (fun j _ => hfac j) fun j _ =>
        pow_le_one₀ (by linarith [hmass (2 ^ j)]) (by linarith [cdf_nonneg hp (2 ^ j)])
    nlinarith [hfac i]
  have h2 : (1 - cdf p (2 ^ i)) ^ 2 ^ (n - i) ≤ (1 - cdf p L) ^ 2 ^ (n - i) :=
    pow_le_pow_left₀ (by linarith [hmass (2 ^ i)]) (by linarith [cdf_mono hp hL]) _
  rw [reachPhase, prod_range_succ]
  have h3 := reachPhase_le_one hp hmass n
  have h4 := phaseFail_nonneg hmass n
  rw [reachPhase] at h3
  nlinarith

-- A power of two between `y` and `2 y`, for `y ≥ 1`.
private lemma exists_two_pow {y : ℝ} (hy : 1 ≤ y) : ∃ r : ℕ, y ≤ 2 ^ r ∧ (2 : ℝ) ^ r < 2 * y := by
  classical
  have hex : ∃ r : ℕ, y ≤ 2 ^ r := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt y (by norm_num : (1 : ℝ) < 2)
    exact ⟨r, hr.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    linarith
  · obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ y ≤ 2 ^ r := Nat.find_min hex (by omega)
    rw [hr, pow_succ]
    linarith [not_le.1 hlt]

-- `(1 - f)^m ≤ 1/2` when `m f ≥ 1`.
private lemma one_sub_pow_le_half {f : ℝ} (hf1 : f ≤ 1) {m : ℕ} (hm : 1 ≤ m * f) :
    (1 - f) ^ m ≤ 1 / 2 := by
  have h1 := (Cslib.Algorithms.Lean.RandomizedConversion.allMiss_le_exp (sub_nonneg.2 hf1) le_rfl
    m).2
  have h2 : Real.exp (-f * m) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
  linarith

-- `2 s ≤ 2^s`.
private lemma two_mul_le_two_pow (s : ℕ) : 2 * s ≤ 2 ^ s := by
  rcases s with _ | s
  · simp
  · have := Nat.lt_two_pow_self (n := s)
    rw [pow_succ]
    omega

-- `∑_{s < M} (a + s) / 2^s = 2 a + 2 - (2 a + 2 M + 2) / 2^M`.
private lemma sum_tail (a : ℝ) (M : ℕ) :
    ∑ s ∈ range M, (a + s) * (1 / 2) ^ s = 2 * a + 2 - (2 * a + 2 * M + 2) * (1 / 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

-- `∑_{n < K} (n + 1) 2^n ≤ K 2^K`.
private lemma sum_head (K : ℕ) : ∑ n ∈ range K, ((n : ℝ) + 1) * 2 ^ n ≤ K * 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) K]

/-! ### The theorems -/

/-- **The cost by phases of a restart schedule that does not know the law.** An attempt at a
problem ends with a right answer after exactly $t$ tokens with probability $p_t \ge 0$, for
$t = 1, 2, \dots$, and never ends otherwise; let $F(L) = \sum_{t \le L} p_t$,
with $F(L) \le 1$ for every $L$. Attempts are independent, and an attempt with the cutoff $L$ is
stopped after $L$ tokens. In the phase $n = 0, 1, 2, \dots$, for each $i = 0, \dots, n$, the
schedule makes $2^{n - i}$ attempts with the cutoff $2^i$. Let

$$Q_n = \prod_{k < n} \prod_{i \le k} \bigl(1 - F(2^i)\bigr)^{2^{k - i}}$$

be the probability that all the attempts of the phases before $n$ fail. Every attempt of a phase
that is reached is charged its full cutoff, $(n + 1) 2^n$ tokens for the phase $n$, and
$\sum_n Q_n (n + 1) 2^n$ is the cost by phases. Then for every cutoff $L$ with $F(L) > 0$, and
$c = L / F(L)$, the series converges and

$$\sum_n Q_n (n + 1) 2^n \le 8 c\, (13 + 3 \log_2 c).$$

Source: derived here. A bound of the same kind, for a universal sequence of cutoffs that does not
depend on the law, is in M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas
Algorithms*, Information Processing Letters 47, 1993 (not read; unverified): its mean running time
is at most a constant times $\ell (\log \ell + 1)$, where $\ell$ is the best mean running time over
the fixed cutoffs. Derived here: the schedule in phases, the cost by phases, the bound with $c = L /
F(L)$ for every cutoff $L$, its constants, and the proof. -/
theorem universal_restart (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1) {L : ℕ}
    (hF : 0 < cdf p L) :
    Summable (phaseCost p) ∧
      ∑' n, phaseCost p n ≤ 8 * (L / cdf p L) * (13 + 3 * Real.logb 2 (L / cdf p L)) := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by simp [h, RestartAfterCutoff.cdf] at hF
  set f := cdf p L with hfdef
  have hf1 : f ≤ 1 := hmass L
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨i, hi1, hi2⟩ := exists_two_pow hLr
  obtain ⟨r, hr1, hr2⟩ := exists_two_pow (one_le_one_div hF hf1)
  have hLi : L ≤ 2 ^ i := by exact_mod_cast hi1
  set N := i + r with hN
  -- the terms after the phase `N`
  have htail : ∀ s : ℕ, phaseCost p (N + 1 + s) ≤ 2 ^ (N + 1) * ((N + 2 + s) * (1 / 2) ^ s) := by
    intro s
    have h1 := reachPhase_succ_le hp hmass hLi (show i ≤ N + s by omega)
    have h2 : (1 - f) ^ 2 ^ (N + s - i) = ((1 - f) ^ 2 ^ r) ^ 2 ^ s := by
      rw [← pow_mul, ← pow_add, show N + s - i = r + s by omega]
    have h3 : (1 - f) ^ 2 ^ r ≤ 1 / 2 :=
      one_sub_pow_le_half hf1 (by
        have := mul_le_mul_of_nonneg_right hr1 hF.le
        rw [one_div, inv_mul_cancel₀ hF.ne'] at this
        push_cast
        linarith)
    have h4 : ((1 - f) ^ 2 ^ r) ^ 2 ^ s ≤ (1 / 2 : ℝ) ^ (2 * s) :=
      (pow_le_pow_left₀ (pow_nonneg (by linarith) _) h3 _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (two_mul_le_two_pow s))
    have h5 : reachPhase p (N + 1 + s) ≤ (1 / 2 : ℝ) ^ (2 * s) := by
      rw [show N + 1 + s = N + s + 1 by omega]
      exact h1.trans (h2 ▸ h4)
    rw [phaseCost]
    calc reachPhase p (N + 1 + s) * ((((N + 1 + s : ℕ) : ℝ) + 1) * 2 ^ (N + 1 + s))
        ≤ (1 / 2 : ℝ) ^ (2 * s) * ((((N + 1 + s : ℕ) : ℝ) + 1) * 2 ^ (N + 1 + s)) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 2 ^ (N + 1) * ((N + 2 + s) * (1 / 2) ^ s) := by
          have e1 : (1 / 2 : ℝ) ^ (2 * s) = (1 / 2) ^ s * (1 / 2) ^ s := by rw [two_mul, pow_add]
          have e2 : (1 / 2 : ℝ) ^ s * 2 ^ s = 1 := by rw [← mul_pow]; norm_num
          rw [e1, pow_add]
          push_cast
          linear_combination ((2 : ℝ) ^ (N + 1) * ((N : ℝ) + 2 + s) * (1 / 2) ^ s) * e2
  -- every partial sum is at most `2^(N+1) (3 N + 7)`
  have hpartial : ∀ M, ∑ n ∈ range M, phaseCost p n ≤ 2 ^ (N + 1) * (3 * N + 7) := by
    intro M
    have hnn : ∀ n, 0 ≤ phaseCost p n := fun n =>
      mul_nonneg (reachPhase_nonneg hmass n) (by positivity)
    calc ∑ n ∈ range M, phaseCost p n ≤ ∑ n ∈ range (N + 1 + M), phaseCost p n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun n _ _ => hnn n
      _ = ∑ n ∈ range (N + 1), phaseCost p n + ∑ s ∈ range M, phaseCost p (N + 1 + s) :=
          sum_range_add _ _ _
      _ ≤ ∑ n ∈ range (N + 1), ((n : ℝ) + 1) * 2 ^ n +
            ∑ s ∈ range M, (2 : ℝ) ^ (N + 1) * (((N : ℝ) + 2 + s) * (1 / 2) ^ s) := by
          refine add_le_add (sum_le_sum fun n _ => ?_) (sum_le_sum fun s _ => htail s)
          rw [phaseCost]
          have := reachPhase_le_one hp hmass n
          have : (0 : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ n := by positivity
          nlinarith
      _ ≤ ((N : ℝ) + 1) * 2 ^ (N + 1) + 2 ^ (N + 1) * (2 * ((N : ℝ) + 2) + 2) := by
          rw [← mul_sum, sum_tail]
          have h1 := sum_head (N + 1)
          push_cast at h1
          have h2 : 0 ≤ (2 * ((N : ℝ) + 2) + 2 * M + 2) * (1 / 2) ^ M := by positivity
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (N + 1)]
      _ = 2 ^ (N + 1) * (3 * N + 7) := by ring
  have hnn : ∀ n, 0 ≤ phaseCost p n := fun n =>
    mul_nonneg (reachPhase_nonneg hmass n) (by positivity)
  refine ⟨summable_of_sum_range_le hnn hpartial, ?_⟩
  refine (Real.tsum_le_of_sum_range_le hnn hpartial).trans ?_
  -- from the phase `N` to `c = L / F(L)`
  set c := (L : ℝ) / f with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hF]; linarith
  have h2N : (2 : ℝ) ^ N < 4 * c := by
    rw [hN, pow_add, hc]
    have h := mul_lt_mul'' hi2 hr2 (by positivity) (by positivity)
    rw [show 2 * (L : ℝ) * (2 * (1 / f)) = 4 * (L / f) by ring] at h
    exact h
  have hNlog : (N : ℝ) < 2 + Real.logb 2 c := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2N
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    push_cast at h
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have a1 : (2 : ℝ) ^ N * (3 * N + 7) ≤ 4 * c * (3 * N + 7) :=
    mul_le_mul_of_nonneg_right h2N.le (by linarith)
  have a2 : 4 * c * (3 * N + 7) ≤ 4 * c * (13 + 3 * Real.logb 2 c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [pow_succ]
  linarith

end Cslib.MachineLearning.VerifiableRewards.UniversalRestart
