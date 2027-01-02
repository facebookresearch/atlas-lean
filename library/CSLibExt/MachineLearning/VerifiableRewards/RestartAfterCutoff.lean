/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Ring.GeomSum

/-!
# When to stop an attempt that takes too long and start again

An attempt at a problem ends with a right answer after $T$ tokens, or never does ($T = \infty$).
One can stop an attempt after $L$ tokens and start a new one, independent of the earlier ones. A
strategy is a sequence of cutoffs $L_1, L_2, \dots \ge 1$: the attempt $k$ is stopped after $L_k$
tokens. With $F(L) = P(T \le L)$ and $m(L) = \mathbb{E}\min(T, L)$, the $k$-th attempt is made with
the probability $\prod_{j < k} (1 - F(L_j))$ that all the earlier ones failed, so the mean total
number of tokens until a right answer is $\sum_k \prod_{j < k} (1 - F(L_j))\, m(L_k)$, which is
infinite when the series diverges. In this discrete setting, with an arbitrary fixed sequence of
cutoffs, no sequence has a smaller mean than the infimum over single cutoffs.

## Results

* `restart_cost`: for a law of $T$ on $\{1, 2, \dots\} \cup \{\infty\}$, given by probabilities $p_t
  \ge 0$ of ending after exactly $t$ tokens with $F(L) \le 1$ for every $L$, one cutoff $L$ with
  $F(L) > 0$ costs $m(L) / F(L)$ tokens on average, and for every sequence of cutoffs $L_k \ge 1$,
  either the mean is infinite or it is at least $c^* = \inf \{ m(L) / F(L) : L \ge 1,\ F(L) > 0 \}$.
  If $T$ is at most $K$ when it is finite and $P(T \le K) > 0$, the infimum is attained at a cutoff
  $1 \le L_0 \le K$, so no sequence of cutoffs does better than $L_0$ used for ever. If $T$ is at
  most $K$ when it is finite, a cutoff $L \ge K$ gives $F(L) = F(K)$ and $m(L) = m(K) + (L - K)
  P(T = \infty)$: when $F(K) > 0$, its cost $m(L) / F(L) = (m(K) + (L - K) P(T = \infty)) / F(K)$
  does not depend on $L$ if $P(T = \infty) = 0$, and increases linearly with $L$ otherwise.
* `geometric_no_restart_gain`: when $T$ is geometric with parameter $q \in (0, 1]$, every cutoff $L
  \ge 1$ costs $1 / q$, the best ratio $c^*$ is $1 / q$, and no sequence of cutoffs has a finite
  mean below $1 / q$: restarting does not help.

## Implementation notes

The law of $T$ is given by `p : ℕ → ℝ`, where `p t` is the probability that the attempt ends with a
right answer after exactly `t ≥ 1` tokens (`p 0` is not used); the probabilities `p t` with `t ≥ 1`
are nonnegative and `cdf p L ≤ 1` for every `L`, the rest of the mass being the probability that the
attempt never ends. `cdf p L` is $F(L)$, `truncMean p L` is $m(L)$, `runCost p L k` is the $k$-th
term of the mean total number of tokens of the cutoffs `L : ℕ → ℕ` (from `L 0`), and `bestRatio p`
is $c^*$, read as zero if there is no positive success probability at any finite cutoff. The mean of
a strategy is the sum of the series when it converges.

Proof ideas. One more token adds $1 - F(L)$ to $m(L)$, so $m(L) = \sum_{t < L} (1 - F(t)) \ge 1$
for $L \ge 1$. Since $m(L) \ge c^* F(L)$ for every $L$, the $k$-th term is at least $c^*$ times the
probability that the attempt $k$ is made and succeeds, and these probabilities add up to one minus
the probability that all the attempts fail. If the series converges, its terms tend to $0$, and
each is at least the probability that the earlier attempts failed.

## References

* M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information
  Processing Letters 47(4), 1993, 173–180, doi:10.1016/0020-0190(93)90029-9 (not read; unverified):
  Section 2, Lemma 1, Theorem 3 and equation (7).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.RestartAfterCutoff

open Finset Filter Topology

/-! ### Definitions -/

/-- **Cumulative weight of completion within a token budget.** For real weights $p_t$ indexed by
$t\ge1$ and an integer $L\ge0$, let $F(L)=\sum_{t=1}^L p_t$, zero for $L=0$. For completion
probabilities this is the probability of success within $L$ tokens.

Source: the function $q(t)$, the probability that the running time is at most $t$, of M. Luby, A.
Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information Processing Letters
47(4), 1993, 173–180, Section 2 (not read; unverified), extended here to real weights. -/
def cdf (p : ℕ → ℝ) (L : ℕ) : ℝ := ∑ t ∈ Icc 1 L, p t

/-- **Truncated token-count formula for real weights.** For real weights $p_t$ indexed by $t\ge1$
and an integer $L\ge0$, let $m(L)=\sum_{t=1}^L t p_t+L(1-F(L))$ with $F(L)=\sum_{t=1}^L p_t$. Both
are zero at $L=0$. When the $p_t$ are the probabilities of a law of the number $T \in \{1, 2,
\dots\} \cup \{\infty\}$ of tokens of an attempt, $m(L)$ is the mean of $\min(T, L)$.

Source: for a running-time law, $m(t) = t - \sum_{t' < t} q(t')$ is the numerator of the mean
$\ell(t) = m(t)/q(t)$ in Lemma 1 of M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las
Vegas Algorithms*, Information Processing Letters 47(4), 1993, 173–180, Section 2 (not read;
unverified), where $q(t)$ is the probability that the running time is at most $t$. Here the formula
accepts arbitrary real weights. -/
def truncMean (p : ℕ → ℝ) (L : ℕ) : ℝ := ∑ t ∈ Icc 1 L, (t : ℝ) * p t + L * (1 - cdf p L)

/-- **Weighted cost term for one attempt in a restart sequence.** For real weights $p_t$ indexed by
$t\ge1$, nonnegative integer cutoffs $L_0,L_1,\dots$ and an integer $k\ge0$, the term is
$\prod_{0\le j<k}(1-F(L_j))\,m(L_k)$, where $F(L)=\sum_{t=1}^L p_t$ and $m(L)=\sum_{t=1}^L t
p_t+L(1-F(L))$. The empty product is one. For independent attempts with common completion
probabilities $p_t$, this is the probability of reaching attempt $k$ times its mean truncated cost.

Source: the mean cost of a restart sequence for Las Vegas algorithms is studied in Section 2 of M.
Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information
Processing Letters 47(4), 1993, 173–180 (not read; unverified). Writing one term as the probability
of reaching an attempt times its truncated cost is the notation used here. -/
def runCost (p : ℕ → ℝ) (L : ℕ → ℕ) (k : ℕ) : ℝ :=
  (∏ j ∈ range k, (1 - cdf p (L j))) * truncMean p (L k)

/-- **Infimum of truncated cost divided by positive cumulative weight, with zero for an empty or
unbounded-below set.** For real weights $p_t$ indexed by $t\ge1$, put $F(L)=\sum_{t=1}^L p_t$ and
$m(L)=\sum_{t=1}^L t p_t+L(1-F(L))$. Over positive integers $L$ with $F(L)>0$, take the infimum of
$m(L)/F(L)$, read as zero if the set is empty or unbounded below.

Source: the infimum $\ell = \inf_t \ell(t)$ of the means of the strategies that repeat one cutoff,
in M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas Algorithms*, Information
Processing Letters 47(4), 1993, 173–180, Section 2 (not read; unverified), written here as an
infimum with explicit conventions for arbitrary weights. -/
noncomputable def bestRatio (p : ℕ → ℝ) : ℝ :=
  ⨅ L : {L : ℕ // 1 ≤ L ∧ 0 < cdf p L}, truncMean p L / cdf p L

/-! ### The truncated mean -/

private lemma cdf_zero (p : ℕ → ℝ) : cdf p 0 = 0 := by simp [cdf]

private lemma cdf_succ (p : ℕ → ℝ) (L : ℕ) : cdf p (L + 1) = cdf p L + p (L + 1) := by
  rw [cdf, cdf, sum_Icc_succ_top (by omega)]

private lemma truncMean_zero (p : ℕ → ℝ) : truncMean p 0 = 0 := by simp [truncMean]

-- One more token adds the probability `1 - F(L)` that the attempt is still running.
private lemma truncMean_succ (p : ℕ → ℝ) (L : ℕ) :
    truncMean p (L + 1) = truncMean p L + (1 - cdf p L) := by
  rw [truncMean, truncMean, sum_Icc_succ_top (by omega), cdf_succ]
  push_cast
  ring

-- `m(L) = ∑_{t < L} (1 - F(t))`.
private lemma truncMean_eq_sum (p : ℕ → ℝ) (L : ℕ) :
    truncMean p L = ∑ t ∈ range L, (1 - cdf p t) := by
  induction L with
  | zero => simp [truncMean_zero]
  | succ L ih => rw [truncMean_succ, ih, sum_range_succ]

variable {p : ℕ → ℝ}

private lemma cdf_nonneg (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (L : ℕ) : 0 ≤ cdf p L :=
  sum_nonneg fun t ht => hp t (mem_Icc.1 ht).1

private lemma truncMean_nonneg (hmass : ∀ L, cdf p L ≤ 1) (L : ℕ) : 0 ≤ truncMean p L := by
  rw [truncMean_eq_sum]
  exact sum_nonneg fun t _ => by linarith [hmass t]

-- An attempt of at least one token costs at least one token.
private lemma one_le_truncMean (hmass : ∀ L, cdf p L ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ truncMean p L := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [truncMean_eq_sum, sum_range_succ']
  have h0 : 0 ≤ ∑ t ∈ range L', (1 - cdf p (t + 1)) :=
    sum_nonneg fun t _ => by linarith [hmass (t + 1)]
  rw [cdf_zero]
  linarith

-- The ratios `m(L) / F(L)` are bounded below by `0`.
private lemma bddBelow_ratio (hmass : ∀ L, cdf p L ≤ 1) :
    BddBelow (Set.range fun L : {L : ℕ // 1 ≤ L ∧ 0 < cdf p L} => truncMean p L / cdf p L) :=
  ⟨0, by
    rintro _ ⟨L, rfl⟩
    exact div_nonneg (truncMean_nonneg hmass L) L.2.2.le⟩

-- `m(L) ≥ c* F(L)` for every cutoff.
private lemma bestRatio_mul_le (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1) (L : ℕ)
    (hL : 1 ≤ L) : bestRatio p * cdf p L ≤ truncMean p L := by
  rcases (cdf_nonneg hp L).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact truncMean_nonneg hmass L
  · have h := ciInf_le (bddBelow_ratio hmass) (⟨L, hL, hpos⟩ : {L : ℕ // 1 ≤ L ∧ 0 < cdf p L})
    rw [← le_div_iff₀ hpos]
    exact h

/-! ### The theorems -/

/-- **For independent attempts with the same token-count law and positive integer cutoffs, no fixed
sequence has finite mean cost below the infimum for repeated cutoffs with positive success
probability.** An attempt at a problem ends with a right answer after exactly $t$ tokens with
probability $p_t \ge 0$, for $t = 1, 2, \dots$, and never ends with the probability $1 - \sum_{t \ge
1} p_t$; let $F(L) = \sum_{t \le L} p_t \le 1$ for every $L$, and let $m(L) = \sum_{t \le L} t p_t +
L (1 - F(L))$, the mean number of tokens of an attempt stopped after $L$ tokens. Attempts are
independent. For fixed positive integer cutoffs $L_1,L_2,\dots$, term $k$ is $\prod_{1\le
j<k}(1-F(L_j))\,m(L_k)$, the probability of reaching attempt $k$ times its mean truncated cost. The
mean total cost is the sum of the series, infinite if it diverges. Let $c^* = \inf \{ m(L) / F(L) :
L \ge 1,\ F(L) > 0 \}$, with $\inf \emptyset = 0$. Then:

1. for one cutoff $L$ used for ever, with $F(L) > 0$, the series converges to $m(L) / F(L)$;
2. for every sequence of cutoffs $L_k \ge 1$ and every $N$, the sum of the first $N$ terms is at
   least $c^* (1 - \prod_{k \le N} (1 - F(L_k)))$; and either the mean is infinite or it is at
   least $c^*$;
3. if $p_t = 0$ for every $t > K$ and $p_t > 0$ for some $t \ge 1$, then $c^* = m(L_0) / F(L_0)$
   for some cutoff $1 \le L_0 \le K$ with $F(L_0) > 0$;
4. if $p_t = 0$ for every $t > K$, then $F(L) = F(K)$ and $m(L) = m(K) + (L - K)(1 - F(K))$ for
   every $L \ge K$.

Source: item 1 is Lemma 1 of M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas
Algorithms*, Information Processing Letters 47(4), 1993, 173–180, Section 2 (not read; unverified):
the strategy that repeats the cutoff $t$ has the mean $\ell(t)$. The bound by $c^*$ of the mean in
item 2 is their Theorem 3, proved there by writing the mean of a strategy as $\sum_i g_i\,
\ell(t_i)$, where $g_i$ is the probability that the attempt $i$ succeeds (their equation (7)).
Derived here: the bound on the partial sums in item 2, and items 3 and 4, with their proofs. -/
theorem restart_cost (hp : ∀ t, 1 ≤ t → 0 ≤ p t) (hmass : ∀ L, cdf p L ≤ 1) :
    (∀ L, 0 < cdf p L → HasSum (runCost p fun _ => L) (truncMean p L / cdf p L)) ∧
    (∀ L : ℕ → ℕ, (∀ k, 1 ≤ L k) →
      (∀ N, bestRatio p * (1 - ∏ k ∈ range N, (1 - cdf p (L k))) ≤
        ∑ k ∈ range N, runCost p L k) ∧
      (Summable (runCost p L) → bestRatio p ≤ ∑' k, runCost p L k)) ∧
    (∀ K, (∀ t, K < t → p t = 0) → (∃ t, 1 ≤ t ∧ 0 < p t) →
      ∃ L₀, 1 ≤ L₀ ∧ L₀ ≤ K ∧ 0 < cdf p L₀ ∧ truncMean p L₀ / cdf p L₀ = bestRatio p) ∧
    (∀ K, (∀ t, K < t → p t = 0) → ∀ L, K ≤ L →
      cdf p L = cdf p K ∧ truncMean p L = truncMean p K + (L - K) * (1 - cdf p K)) := by
  -- cutoffs past the support
  have past : ∀ K, (∀ t, K < t → p t = 0) → ∀ L, K ≤ L →
      cdf p L = cdf p K ∧ truncMean p L = truncMean p K + (L - K) * (1 - cdf p K) := by
    intro K hK L hKL
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKL
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_add_right K d)
      have hz : p (K + d + 1) = 0 := hK _ (by omega)
      rw [← add_assoc, cdf_succ, truncMean_succ, h1, hz, add_zero, h2]
      refine ⟨rfl, ?_⟩
      push_cast
      ring
  refine ⟨fun L hL => ?_, fun L hL => ?_, fun K hK ⟨t, ht1, htp⟩ => ?_, past⟩
  · -- one cutoff: a geometric series
    have hq0 : 0 ≤ 1 - cdf p L := by linarith [hmass L]
    have hq1 : 1 - cdf p L < 1 := by linarith
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_right (truncMean p L)
    simp only [sub_sub_cancel] at h
    convert h using 1
    · funext k
      simp [runCost, prod_const]
    · rw [div_eq_mul_inv, mul_comm]
  · -- no sequence of cutoffs does better
    set P : ℕ → ℝ := fun N => ∏ k ∈ range N, (1 - cdf p (L k)) with hPdef
    have hP0 : ∀ N, 0 ≤ P N := fun N => prod_nonneg fun k _ => by linarith [hmass (L k)]
    have hPsucc : ∀ N, P (N + 1) = P N * (1 - cdf p (L N)) := fun N => by
      simp only [hPdef, prod_range_succ]
    have hterm : ∀ k, bestRatio p * (P k - P (k + 1)) ≤ runCost p L k := fun k => by
      rw [hPsucc, runCost]
      have h := bestRatio_mul_le hp hmass (L k) (hL k)
      have := mul_le_mul_of_nonneg_left h (hP0 k)
      change bestRatio p * (P k - P k * (1 - cdf p (L k))) ≤ P k * truncMean p (L k)
      nlinarith
    have hpartial : ∀ N, bestRatio p * (1 - P N) ≤ ∑ k ∈ range N, runCost p L k := fun N => by
      have htel : ∑ k ∈ range N, bestRatio p * (P k - P (k + 1)) = bestRatio p * (1 - P N) := by
        rw [← mul_sum, sum_range_sub']
        simp [hPdef]
      rw [← htel]
      exact sum_le_sum fun k _ => hterm k
    refine ⟨hpartial, fun hsum => ?_⟩
    -- the probability that all attempts fail tends to `0`
    have hPle : ∀ N, P N ≤ runCost p L N := fun N => by
      rw [runCost]
      have := one_le_truncMean hmass (hL N)
      nlinarith [hP0 N]
    have hPlim : Tendsto P atTop (𝓝 0) :=
      squeeze_zero hP0 hPle hsum.tendsto_atTop_zero
    have hle : ∀ N, bestRatio p ≤ ∑' k, runCost p L k + bestRatio p * P N := fun N => by
      have h1 := hpartial N
      have h2 : ∑ k ∈ range N, runCost p L k ≤ ∑' k, runCost p L k :=
        hsum.sum_le_tsum _ fun k _ => by
          rw [runCost]
          exact mul_nonneg (hP0 k) (truncMean_nonneg hmass _)
      linarith
    have hlim : Tendsto (fun N => ∑' k, runCost p L k + bestRatio p * P N) atTop
        (𝓝 (∑' k, runCost p L k + bestRatio p * 0)) :=
      tendsto_const_nhds.add (hPlim.const_mul _)
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hle
  · -- finite support: a best cutoff exists among `1, …, K`
    have htK : t ≤ K := by
      by_contra h
      exact htp.ne' (hK t (by omega))
    have hFK : 0 < cdf p K := by
      have h := single_le_sum (f := p) (fun i hi => hp i (mem_Icc.1 hi).1) (mem_Icc.2 ⟨ht1, htK⟩)
      exact lt_of_lt_of_le htp h
    set S := (Icc 1 K).filter fun L => 0 < cdf p L with hS
    have hSne : S.Nonempty := ⟨K, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, hFK⟩⟩
    obtain ⟨L₀, hL₀, hmin⟩ := S.exists_min_image (fun L => truncMean p L / cdf p L) hSne
    rw [mem_filter, mem_Icc] at hL₀
    refine ⟨L₀, hL₀.1.1, hL₀.1.2, hL₀.2, le_antisymm ?_ ?_⟩
    · -- every admissible cutoff has a ratio at least that of `L₀`
      have : Nonempty {L : ℕ // 1 ≤ L ∧ 0 < cdf p L} := ⟨⟨L₀, hL₀.1.1, hL₀.2⟩⟩
      refine le_ciInf fun L => ?_
      rcases le_or_gt (L : ℕ) K with hLK | hLK
      · exact hmin L (mem_filter.2 ⟨mem_Icc.2 ⟨L.2.1, hLK⟩, L.2.2⟩)
      · obtain ⟨h1, h2⟩ := past K hK L hLK.le
        have hK' := hmin K (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, hFK⟩)
        refine hK'.trans ?_
        change truncMean p K / cdf p K ≤ truncMean p L / cdf p L
        rw [h1, h2]
        have : 0 ≤ ((L : ℕ) - K : ℝ) * (1 - cdf p K) :=
          mul_nonneg (by have : (K : ℝ) ≤ (L : ℕ) := by exact_mod_cast hLK.le
                         linarith) (by linarith [hmass K])
        exact div_le_div_of_nonneg_right (by linarith) hFK.le
    · exact ciInf_le (bddBelow_ratio hmass) (⟨L₀, hL₀.1.1, hL₀.2⟩ :
        {L : ℕ // 1 ≤ L ∧ 0 < cdf p L})

/-- **For independent geometric attempts of common parameter $0<q\le1$, no fixed sequence of
positive integer cutoffs has finite mean cost below $1/q$.** Let $0 < q \le 1$ and let an attempt
end with a right answer after exactly $t$ tokens with probability $p_t = q (1 - q)^{t - 1}$, for
$t = 1, 2, \dots$. Let $F(L) = \sum_{t \le L} p_t$, let $m(L) = \sum_{t \le L} t p_t + L (1 - F(L))$
be the mean number of tokens of an attempt stopped after $L$ tokens, and let $c^* = \inf \{ m(L) /
F(L) : L \ge 1,\ F(L) > 0 \}$. For independent attempts with fixed positive integer cutoffs
$L_1,L_2,\dots$, the mean total cost is $\sum_{k\ge1}\prod_{1\le j<k}(1-F(L_j))\,m(L_k)$, read as
infinite if the series diverges. Then:

1. $F(L) = 1 - (1 - q)^L$ for every $L$;
2. $m(L) / F(L) = 1 / q$ for every cutoff $L \ge 1$;
3. $c^* = 1 / q$;
4. for every sequence of cutoffs $L_k \ge 1$, either the mean is infinite or it is at least
   $1 / q$.

Source: items 1 to 3 are derived here by a direct computation; item 4 is the case of the geometric
law of Theorem 3 of M. Luby, A. Sinclair and D. Zuckerman, *Optimal Speedup of Las Vegas
Algorithms*, Information Processing Letters 47(4), 1993, 173–180, Section 2 (not read;
unverified). -/
theorem geometric_no_restart_gain {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let p : ℕ → ℝ := fun t => q * (1 - q) ^ (t - 1)
    (∀ L, cdf p L = 1 - (1 - q) ^ L) ∧
    (∀ L, 1 ≤ L → truncMean p L / cdf p L = 1 / q) ∧
    bestRatio p = 1 / q ∧
    ∀ L : ℕ → ℕ, (∀ k, 1 ≤ L k) → Summable (runCost p L) → 1 / q ≤ ∑' k, runCost p L k := by
  intro p
  have hr0 : 0 ≤ 1 - q := by linarith
  have hr1 : 1 - q < 1 := by linarith
  have hF : ∀ L, cdf p L = 1 - (1 - q) ^ L := fun L => by
    induction L with
    | zero => simp [cdf_zero]
    | succ L ih =>
      rw [cdf_succ, ih]
      simp only [p, Nat.add_sub_cancel, pow_succ]
      ring
  have hmass : ∀ L, cdf p L ≤ 1 := fun L => by
    rw [hF]
    linarith [pow_nonneg hr0 L]
  have hp : ∀ t, 0 ≤ p t := fun t => mul_nonneg hq0.le (pow_nonneg hr0 _)
  have hm : ∀ L, truncMean p L = (1 - (1 - q) ^ L) / q := fun L => by
    rw [truncMean_eq_sum]
    simp only [hF, sub_sub_cancel]
    rw [geom_sum_eq (by linarith : (1 - q) ≠ 1)]
    have hq : q ≠ 0 := hq0.ne'
    field_simp
    ring_nf
    field_simp
  have hratio : ∀ L, 1 ≤ L → truncMean p L / cdf p L = 1 / q := fun L hL => by
    have hpos : 0 < 1 - (1 - q) ^ L := by
      have := pow_lt_one₀ hr0 hr1 (by omega : L ≠ 0)
      linarith
    rw [hm, hF]
    field_simp
  have hbest : bestRatio p = 1 / q := by
    have hpos1 : 0 < cdf p 1 := by rw [hF]; simp; linarith
    have : Nonempty {L : ℕ // 1 ≤ L ∧ 0 < cdf p L} := ⟨⟨1, le_rfl, hpos1⟩⟩
    refine le_antisymm ?_ (le_ciInf fun L => (hratio L L.2.1).ge)
    rw [← hratio 1 le_rfl]
    exact ciInf_le (bddBelow_ratio hmass) (⟨1, le_rfl, hpos1⟩ : {L : ℕ // 1 ≤ L ∧ 0 < cdf p L})
  refine ⟨hF, hratio, hbest, fun L hL hsum => ?_⟩
  rw [← hbest]
  exact ((restart_cost (fun t _ => hp t) hmass).2.1 L hL).2 hsum

end Cslib.MachineLearning.VerifiableRewards.RestartAfterCutoff
