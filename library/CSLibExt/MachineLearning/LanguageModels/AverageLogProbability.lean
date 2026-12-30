/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing an answer by its average log-probability

A program has several answers of a language model and must choose one. Appending a token of
probability in $(0,1]$ cannot raise the sum of log-probabilities. One can instead divide this sum by
the number of tokens in a nonempty answer. K. Murray and D. Chiang, *Correcting Length Bias in
Neural Machine Translation*, Proceedings of the Third Conference on Machine Translation (WMT), 2018,
Section 3.1, p. 214 (not read; unverified), describe this normalization as in common use, and Y. Wu,
M. Schuster, Z. Chen, Q. V. Le, M. Norouzi et al., *Google's Neural Machine Translation System:
Bridging the Gap between Human and Machine Translation*, arXiv:1609.08144, 2016, Section 7, p. 12
(not read; unverified), divide by a power $n^\alpha$ of the length with $0 < \alpha < 1$. Which
answers does the division prefer?

An answer of $n \ge 1$ tokens gets from a next-token model the probabilities
$p_1, \dots, p_n \in (0, 1]$ of its tokens, each given the tokens before it. Its log-probability is
$\ell = \log p_1 + \dots + \log p_n$, and for $\alpha \ge 0$ its score is $\ell/n^\alpha$:
$\alpha = 0$ gives the sum, $\alpha = 1$ the average.

* `logProb`: the sum $\ell$ of the logarithms of the token probabilities.
* `lengthScore`: the score $\ell/n^\alpha$.
* `logProb_append_le`: going on with a token of probability $0 < q \le 1$ never raises $\ell$, and
  keeps it exactly when $q = 1$.
* `average_append_iff`: for an answer of $n \ge 1$ tokens, going on with a token of probability
  $q$ raises the average $\ell/n$ exactly when $\log q > \ell/n$, and keeps it exactly when
  $\log q = \ell/n$.
* `filler`: for $n \ge 1$ and $\alpha > 0$, going on with $m$ tokens of probability $1$ gives the
  score $\ell/(n + m)^\alpha$, which increases strictly with $m$ when $\ell < 0$ and tends to $0$;
  it is above $-s$, for $s > 0$, exactly when $(n + m)^\alpha > -\ell/s$.
* `average_eventually_ge`: if from some token on every token has log-probability at least
  $-\varepsilon$, then for every $\delta > 0$ the average over the first $N$ tokens is at least
  $-\varepsilon - \delta$ for every large $N$.
* `two_orders`: for the numerical lists of two entries $1/2$ and six entries $7/10$, the sum prefers
  the first list and the average the second. No common next-token model is assumed.

**Reading.** Every token that is easier to predict than the answer was on average so far raises its
average. For every exponent $\alpha > 0$, enough tokens of probability $1$ at the end bring the
score of an answer above the score of any given answer of negative score.

Not claimed: that real models give filler such probabilities, what readers prefer, other penalties
for length.

## References

* K. Murray and D. Chiang, *Correcting Length Bias in Neural Machine Translation*, Proceedings of
  the Third Conference on Machine Translation (WMT), 2018, Section 3.1, p. 214 (not read;
  unverified).
* Y. Wu, M. Schuster, Z. Chen, Q. V. Le, M. Norouzi et al., *Google's Neural Machine Translation
  System: Bridging the Gap between Human and Machine Translation*, arXiv:1609.08144, 2016, Section
  7, p. 12 (not read; unverified).
* Y. Meng, M. Xia and D. Chen, *SimPO: Simple Preference Optimization with a Reference-Free Reward*,
  Advances in Neural Information Processing Systems 37 (NeurIPS), 2024, equations (3) and (4) (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.AverageLogProbability

open Real Filter Topology Finset

/-- **Log-probability of an answer.** For a list $p = (p_1, \dots, p_n)$ of real numbers, the sum
$\ell(p) = \log p_1 + \dots + \log p_n$, with the natural logarithm extended by $\log 0 = 0$ and
$\log x = \log(-x)$ for $x < 0$; it is $0$ for the empty list. When $p_1, \dots, p_n \in (0, 1]$ are
the probabilities that a next-token model gives to the tokens of an answer, each given the tokens
before it, $\ell(p)$ is called the log-probability of the answer.

Source: the score $s(e) = \sum_i \log P(e_i \mid e_{1:i-1})$ of a translation in K. Murray and D.
Chiang, *Correcting Length Bias in Neural Machine Translation*, Proceedings of the Third Conference
on Machine Translation (WMT), 2018, Section 3.1, p. 214 (not read; unverified); here for every list
of real numbers. -/
noncomputable def logProb (p : List ℝ) : ℝ := (p.map Real.log).sum

/-- **Length-normalized score.** For a real number $\alpha$ and a list $p$ of $n$ real numbers, the
score $S_\alpha(p) = \ell(p)/n^\alpha$, where $\ell(p)$ is the sum of the logarithms of the entries
of $p$, with $\log 0 = 0$ and $\log x = \log(-x)$ for $x < 0$, $n^\alpha$ is the real power and a
quotient by $0$ is $0$; $\alpha = 0$ gives $\ell(p)$ and $\alpha = 1$ the average $\ell(p)/n$.

Source: for $\alpha = 1$, the length normalization $s'(e) = s(e)/m$ of K. Murray and D. Chiang,
*Correcting Length Bias in Neural Machine Translation*, Proceedings of the Third Conference on
Machine Translation (WMT), 2018, Section 3.1, p. 214 (not read; unverified), who describe it as in
common use, and the average log-likelihood of Y. Meng, M. Xia and D. Chen, *SimPO: Simple Preference
Optimization with a Reference-Free Reward*, Advances in Neural Information Processing Systems 37
(NeurIPS), 2024, equations (3) and (4) (not read; unverified); for $0 < \alpha < 1$, the division by
the length to the power $\alpha$ of Y. Wu, M. Schuster, Z. Chen, Q. V. Le, M. Norouzi et al.,
*Google's Neural Machine Translation System: Bridging the Gap between Human and Machine
Translation*, arXiv:1609.08144, 2016, Section 7, p. 12 (not read; unverified). Here for every real
$\alpha$ and every list of real numbers. -/
noncomputable def lengthScore (α : ℝ) (p : List ℝ) : ℝ := logProb p / (p.length : ℝ) ^ α

-- Appending a token adds its logarithm.
private theorem logProb_append (p : List ℝ) (q : ℝ) : logProb (p ++ [q]) = logProb p + log q := by
  simp [logProb]

-- Appending tokens of probability one keeps the sum of logarithms.
private theorem logProb_append_replicate (p : List ℝ) (m : ℕ) :
    logProb (p ++ List.replicate m 1) = logProb p := by
  simp [logProb, List.map_replicate]

/-- **Going on with a token of probability $0 < q \le 1$ never raises the log-probability of an
answer, and keeps it exactly when $q = 1$.** An answer is the list $p = (p_1, \dots, p_n)$ of the
probabilities that a next-token model gives to its tokens, each given the tokens before it; its
log-probability is $\ell(p) = \log p_1 + \dots + \log p_n$, with the natural logarithm extended by
$\log 0 = 0$ and $\log x = \log(-x)$ for $x < 0$, and for a real number $\alpha$ its score is
$S_\alpha(p) = \ell(p)/n^\alpha$, with the real power. Let $p$ be a list of real numbers and
$0 < q \le 1$. Then:

1. $\ell(p, q) \le \ell(p)$;
2. $\ell(p, q) = \ell(p)$ if and only if $q = 1$.

Source: derived here. -/
theorem logProb_append_le (p : List ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    logProb (p ++ [q]) ≤ logProb p ∧ (logProb (p ++ [q]) = logProb p ↔ q = 1) := by
  rw [logProb_append]
  have hle : log q ≤ 0 := log_nonpos hq0.le hq1
  refine ⟨by linarith, ⟨fun h => ?_, fun h => by rw [h, log_one, add_zero]⟩⟩
  have h0 : log q = 0 := by linarith
  rcases log_eq_zero.1 h0 with h | h | h
  · linarith
  · exact h
  · linarith

/-- **For an answer of $n \ge 1$ tokens, going on with a token of probability $q$ raises the average
log-probability exactly when $\log q$ is above it, and keeps it exactly when $\log q$ equals it.**
An answer is the list $p = (p_1, \dots, p_n)$ of the probabilities that a next-token model gives to
its tokens, each given the tokens before it; its log-probability is
$\ell(p) = \log p_1 + \dots + \log p_n$, with the natural logarithm extended by $\log 0 = 0$ and
$\log x = \log(-x)$ for $x < 0$, and for a real number $\alpha$ its score is
$S_\alpha(p) = \ell(p)/n^\alpha$, with the real power. Let $p$ be a nonempty list of real numbers
and $q$ a real number. Then:

1. $S_1(p) < S_1(p, q)$ if and only if $S_1(p) < \log q$;
2. $S_1(p, q) = S_1(p)$ if and only if $\log q = S_1(p)$.

Source: derived here. -/
theorem average_append_iff {p : List ℝ} (hp : p ≠ []) (q : ℝ) :
    (lengthScore 1 p < lengthScore 1 (p ++ [q]) ↔ lengthScore 1 p < log q) ∧
      (lengthScore 1 (p ++ [q]) = lengthScore 1 p ↔ log q = lengthScore 1 p) := by
  have hn : (0 : ℝ) < p.length := by
    have := List.length_pos_of_ne_nil hp
    exact_mod_cast this
  simp only [lengthScore, rpow_one, logProb_append, List.length_append, List.length_singleton]
  push_cast
  generalize logProb p = L
  generalize (p.length : ℝ) = n at hn ⊢
  have hn1 : 0 < n + 1 := by linarith
  constructor
  · rw [div_lt_div_iff₀ hn hn1, div_lt_iff₀ hn]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_div_iff hn1.ne' hn.ne', eq_div_iff hn.ne']
    constructor <;> intro h <;> nlinarith

/-- **For an answer of $n \ge 1$ tokens and an exponent $\alpha > 0$, going on with $m$ tokens of
probability $1$ gives the score $\ell/(n + m)^\alpha$, which increases strictly with $m$ when
$\ell < 0$, tends to $0$, and is above $-s$, for $s > 0$, exactly when $(n + m)^\alpha > -\ell/s$.**
An answer is the list $p = (p_1, \dots, p_n)$ of the probabilities that a next-token model gives to
its tokens, each given the tokens before it; its log-probability is
$\ell(p) = \log p_1 + \dots + \log p_n$, with the natural logarithm extended by $\log 0 = 0$ and
$\log x = \log(-x)$ for $x < 0$, and for a real number $\alpha$ its score is
$S_\alpha(p) = \ell(p)/n^\alpha$, with the real power. Let $p$ be a list of $n \ge 1$ real numbers,
$\ell = \ell(p)$, $\alpha > 0$, and let $p^{(m)}$ be $p$ followed by $m$ entries equal to $1$. Then:

1. $S_\alpha(p^{(m)}) = \ell/(n + m)^\alpha$ for every $m$;
2. if $\ell < 0$, then $S_\alpha(p^{(m)})$ is strictly increasing in $m$;
3. $S_\alpha(p^{(m)}) \to 0$ as $m \to \infty$;
4. for every $s > 0$ and every $m$, $-s < S_\alpha(p^{(m)})$ if and only if
   $-\ell/s < (n + m)^\alpha$.

Source: derived here. -/
theorem filler {p : List ℝ} (hp : p ≠ []) {α : ℝ} (hα : 0 < α) :
    (∀ m : ℕ, lengthScore α (p ++ List.replicate m 1) =
        logProb p / ((p.length + m : ℕ) : ℝ) ^ α) ∧
      (logProb p < 0 → StrictMono fun m : ℕ => lengthScore α (p ++ List.replicate m 1)) ∧
      Tendsto (fun m : ℕ => lengthScore α (p ++ List.replicate m 1)) atTop (𝓝 0) ∧
      ∀ (s : ℝ) (m : ℕ), 0 < s →
        (-s < lengthScore α (p ++ List.replicate m 1) ↔
          -logProb p / s < ((p.length + m : ℕ) : ℝ) ^ α) := by
  have hn : 0 < p.length := List.length_pos_of_ne_nil hp
  have hform : ∀ m : ℕ, lengthScore α (p ++ List.replicate m 1) =
      logProb p / ((p.length + m : ℕ) : ℝ) ^ α := fun m => by
    simp only [lengthScore, logProb_append_replicate, List.length_append, List.length_replicate]
  have hpos : ∀ m : ℕ, (0 : ℝ) < ((p.length + m : ℕ) : ℝ) ^ α := fun m =>
    rpow_pos_of_pos (by exact_mod_cast (show 0 < p.length + m by omega)) α
  refine ⟨hform, fun hL => ?_, ?_, fun s m hs => ?_⟩
  · intro m₁ m₂ h12
    simp only [hform]
    have hmono : ((p.length + m₁ : ℕ) : ℝ) ^ α < ((p.length + m₂ : ℕ) : ℝ) ^ α :=
      rpow_lt_rpow (by positivity) (by exact_mod_cast (show p.length + m₁ < p.length + m₂ by omega))
        hα
    rw [div_lt_div_iff₀ (hpos m₁) (hpos m₂)]
    nlinarith
  · simp only [hform]
    have h1 : Tendsto (fun m : ℕ => ((p.length + m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop_of_monotone
        (fun a b h => by omega) fun b => ⟨b, by omega⟩)
    have h2 := (tendsto_rpow_atTop hα).comp h1
    have := h2.inv_tendsto_atTop.const_mul (logProb p)
    rw [mul_zero] at this
    exact this.congr fun m => by simp [div_eq_mul_inv]
  · rw [hform, lt_div_iff₀ (hpos m), div_lt_iff₀ hs]
    constructor <;> intro h <;> linarith

/-- **If from the token $n$ on every token of an endless text has log-probability at least
$-\varepsilon$, then for every $\delta > 0$ the average log-probability of the first $N$ tokens is
at least $-\varepsilon - \delta$ for every large $N$.** Let $q_0,q_1,\dots$ be arbitrary real
numbers, interpreted as conditional token probabilities when in $(0,1]$. Extend the natural
logarithm by $\log 0=0$ and $\log x=\log(-x)$ for $x<0$. Let $\varepsilon$ be a real number and $n$
a natural number with $\log q_i \ge -\varepsilon$ for every $i \ge n$, and let $\delta > 0$. Then
there is $N_0$ such that for every $N \ge N_0$

$$-\varepsilon - \delta \le \frac{\log q_0 + \dots + \log q_{N-1}}{N}.$$

Source: derived here. -/
theorem average_eventually_ge {q : ℕ → ℝ} {ε : ℝ} {n : ℕ}
    (hq : ∀ k, n ≤ k → -ε ≤ log (q k)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, -ε - δ ≤ (∑ k ∈ range N, log (q k)) / N := by
  set C := ∑ i ∈ range n, (log (q i) + ε) with hC
  -- for `N ≥ n`, the sum is at least `C - ε N`
  have hsum : ∀ N, n ≤ N → C - ε * N ≤ ∑ i ∈ range N, log (q i) := by
    intro N hN
    have hsplit : ∑ i ∈ range N, (log (q i) + ε) =
        C + ∑ i ∈ Ico n N, (log (q i) + ε) := by
      rw [hC, sum_range_add_sum_Ico _ hN]
    have hrest : 0 ≤ ∑ i ∈ Ico n N, (log (q i) + ε) :=
      sum_nonneg fun i hi => by linarith [hq i (mem_Ico.1 hi).1]
    have : ∑ i ∈ range N, (log (q i) + ε) = ∑ i ∈ range N, log (q i) + ε * N := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|C| / δ)
  filter_upwards [eventually_ge_atTop (max (max n N₀) 1)] with N hN
  have hNn : n ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  rw [le_div_iff₀ hNpos]
  have hCN : |C| < δ * N := by
    have h1 : |C| / δ < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN0)
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have := hsum N hNn
  nlinarith [neg_abs_le C]

/-- **For an answer of two tokens of probability $1/2$ and an answer of six tokens of probability
$7/10$, the sum of the log-probabilities prefers the first, $2\log(1/2) > 6\log(7/10)$ since
$(7/10)^6 < (1/2)^2$, and their average prefers the second, $\log(1/2) < \log(7/10)$.** For a list
$p$ of $n$ real numbers let $\ell(p)$ be the sum of the logarithms of its entries and
$S_1(p) = \ell(p)/n$ its average. Let $a = (1/2, 1/2)$ and $b = (7/10, \dots, 7/10)$ with six
entries. Then:

1. $\ell(b) < \ell(a)$;
2. $S_1(a) < S_1(b)$;
3. $\ell(a) = 2\log(1/2)$ and $\ell(b) = 6\log(7/10)$;
4. $S_1(a) = \log(1/2)$ and $S_1(b) = \log(7/10)$;
5. $(7/10)^6 < (1/2)^2$.

Source: derived here. -/
theorem two_orders :
    logProb (List.replicate 6 (7 / 10)) < logProb [1 / 2, 1 / 2] ∧
      lengthScore 1 [1 / 2, 1 / 2] < lengthScore 1 (List.replicate 6 (7 / 10)) ∧
      logProb [1 / 2, 1 / 2] = 2 * log (1 / 2) ∧
      logProb (List.replicate 6 (7 / 10)) = 6 * log (7 / 10) ∧
      lengthScore 1 [1 / 2, 1 / 2] = log (1 / 2) ∧
      lengthScore 1 (List.replicate 6 (7 / 10)) = log (7 / 10) ∧
      ((7 : ℝ) / 10) ^ 6 < (1 / 2) ^ 2 := by
  have h1 : logProb [1 / 2, 1 / 2] = 2 * log (1 / 2) := by
    simp [logProb]; ring
  have h2 : logProb (List.replicate 6 (7 / 10)) = 6 * log (7 / 10) := by
    simp [logProb]
    ring
  have h3 : lengthScore 1 [1 / 2, 1 / 2] = log (1 / 2) := by
    rw [lengthScore, h1]
    norm_num
  have h4 : lengthScore 1 (List.replicate 6 (7 / 10)) = log (7 / 10) := by
    rw [lengthScore, h2]; simp
  have hp : ((7 : ℝ) / 10) ^ 6 < (1 / 2) ^ 2 := by norm_num
  refine ⟨?_, ?_, h1, h2, h3, h4, hp⟩
  · rw [h1, h2]
    have := log_lt_log (by positivity) hp
    rw [log_pow, log_pow] at this
    push_cast at this
    linarith
  · rw [h3, h4]
    exact log_lt_log (by norm_num) (by norm_num)

end Cslib.MachineLearning.LanguageModels.AverageLogProbability
