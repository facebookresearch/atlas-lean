/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pairwise-independent strong law of large numbers

For pairwise independent events `A₁, A₂, …` on a probability space with
`∑ P(Aₙ) = ∞`, the counting process `Sₙ = ∑_{i < n} 1_{Aᵢ}` satisfies
`Sₙ / E[Sₙ] → 1` almost surely.

## Source

This formalizes the target "Theorem" (Lecture 9) of
`v1/Atlas/TheoryOfProbability/targets.yaml`: "Suppose `A₁, A₂, …` are pairwise
independent and `∑ P(Aₙ) = ∞`, and write `Sₙ = ∑_{i=1}^n 1_{Aᵢ}`. Then the
ratio `Sₙ / E[Sₙ]` tends a.s. to `1`." Its v1 formalization is
`v1/Atlas/TheoryOfProbability/code/PairwiseIndepSLLN.lean`
(`pairwise_indep_slln`, fully proved in v1).

## Main results

* `ProbabilityTheory.pairwise_indep_slln`: the ratio `Sₙ / E[Sₙ]` tends
  almost surely to `1` for pairwise independent events with divergent
  total probability.
* `ProbabilityTheory.variance_partialSumIndicators_le`: for pairwise
  independent events, `Var(Sₙ) ≤ E[Sₙ]`, since pairwise independence kills
  the covariances and `Var(1_{Aᵢ}) ≤ P(Aᵢ)`.

## Proof outline

Choose a subsequence `φ(k)` with `E[S_{φ(k)}] ≈ (k+1)²` (the first index
whose expectation reaches `(k+1)²`). Along the subsequence, Chebyshev's
inequality plus `Var(Sₙ) ≤ E[Sₙ]` gives tail bounds of order
`1 / (ε² (k+1)²)`, which are summable, so Borel–Cantelli yields a.s.
convergence along the subsequence. The expectations grow slowly along the
subsequence (consecutive ratios tend to `1`) and both `Sₙ` and `E[Sₙ]`
are monotone, so bracketing a general `n` between consecutive subsequence
indices sandwiches `Sₙ / E[Sₙ]` between quantities tending to `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal MeasureTheory

set_option linter.unusedSectionVars false

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Partial sums of indicators.** For sets $A_0, A_1, \dots$ in $\Omega$ and $n \in \mathbb{N}$,
$S_n = \sum_{i < n} 1_{A_i}$ is the sum of the indicators of the first $n$ sets, viewed as a
real-valued function on $\Omega$. -/
def partialSumIndicators (A : ℕ → Set Ω) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range n, (A i).indicator (1 : Ω → ℝ) ω

/-- **The partial sum as a sum of indicator functions.** For sets $A_0, A_1, \dots$ in $\Omega$ and
every $n$, the partial sum $S_n$, defined pointwise by $S_n(\omega) = \sum_{i < n} 1_{A_i}(\omega)$,
equals, as a function on $\Omega$, the sum $\sum_{i < n} 1_{A_i}$ of the real-valued indicator
functions. -/
lemma partialSumIndicators_eq (A : ℕ → Set Ω) (n : ℕ) :
    partialSumIndicators A n = ∑ i ∈ Finset.range n, (A i).indicator (1 : Ω → ℝ) := by
  ext ω; simp only [partialSumIndicators, Finset.sum_apply]

/-- **Independent events have independent indicators.** If two sets $s$ and $t$ are independent
with respect to a probability measure $\mu$, then their real-valued indicator functions $1_s$ and
$1_t$ are independent random variables with respect to $\mu$. -/
lemma indepFun_indicator_of_indepSet {s t : Set Ω} (h : IndepSet s t μ) :
    IndepFun (s.indicator (1 : Ω → ℝ)) (t.indicator (1 : Ω → ℝ)) μ := by
  rw [IndepFun, IndepSet] at *
  exact Kernel.indep_of_indep_of_le_left
    (Kernel.indep_of_indep_of_le_right h
      (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton t (1 : ℝ)))
    (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton s (1 : ℝ))

/-- **Indicators are square-integrable.** If $\mu$ is a probability measure and $s$ is a
measurable set, then the real-valued indicator function $1_s$ lies in $L^2(\mu)$. -/
lemma memLp_indicator_one {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
  memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr (measure_ne_top μ s))

/-- **The square of an indicator is itself.** For every set $s \subseteq \Omega$, the real-valued
indicator function $1_s$ satisfies $1_s^2 = 1_s$. -/
lemma indicator_one_sq (s : Set Ω) :
    s.indicator (1 : Ω → ℝ) ^ 2 = s.indicator 1 := by
  ext ω; simp only [Pi.pow_apply, indicator, Pi.one_apply]; split_ifs <;> ring

/-- **Variance of an indicator is at most its probability.** Let $\mu$ be a probability measure
on $\Omega$ and let $s \subseteq \Omega$ be measurable. Then the indicator function $1_s$
satisfies $\operatorname{Var}_\mu(1_s) \le \mu(s)$.

In fact $\operatorname{Var}_\mu(1_s) = \mu(s)(1 - \mu(s))$. -/
lemma variance_indicator_le {s : Set Ω} (hs : MeasurableSet s) :
    variance (s.indicator (1 : Ω → ℝ)) μ ≤ (μ s).toReal := by
  rw [variance_eq_sub (memLp_indicator_one hs)]
  rw [indicator_one_sq, integral_indicator_one hs, measureReal_def]
  linarith [sq_nonneg ((μ s).toReal)]

/-- **Expectation of a sum of indicators.** Let $\mu$ be a probability measure on $\Omega$ and let
$A_0, A_1, \dots$ be measurable sets. For every $n$, the partial sum
$S_n = \sum_{i < n} 1_{A_i}$ has expectation $E[S_n] = \sum_{i < n} \mu(A_i)$. -/
theorem integral_partialSumIndicators
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    ∫ ω, partialSumIndicators A n ω ∂μ =
    ∑ i ∈ Finset.range n, (μ (A i)).toReal := by
  simp only [partialSumIndicators]
  rw [integral_finsetSum _ (fun i _ => (memLp_indicator_one (hA i)).integrable one_le_two)]
  congr 1 with i
  rw [integral_indicator_one (hA i), measureReal_def]

/-- **Variance of a sum of pairwise independent indicators is at most its mean.** Let $\mu$ be
a probability measure on $\Omega$ and let $A_0, A_1, \dots$ be pairwise independent measurable
subsets of $\Omega$. Then for every $n$, the partial sum $S_n = \sum_{i < n} 1_{A_i}$ satisfies
$\operatorname{Var}(S_n) \le \mathbb{E}[S_n]$, where variance and expectation are taken
with respect to $\mu$.

This follows from $\operatorname{Var}(1_{A_i}) \le \mu(A_i)$ and the fact that pairwise
independence makes covariances vanish. -/
theorem variance_partialSumIndicators_le
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hindep : Pairwise fun i j => IndepSet (A i) (A j) μ)
    (n : ℕ) :
    variance (partialSumIndicators A n) μ ≤
    integral μ (partialSumIndicators A n) := by

  rw [integral_partialSumIndicators A hA n, partialSumIndicators_eq]

  have hmem : ∀ i ∈ Finset.range n, MemLp ((A i).indicator (1 : Ω → ℝ)) 2 μ :=
    fun i _ => memLp_indicator_one (hA i)

  have hindepFun : (↑(Finset.range n) : Set ℕ).Pairwise
      fun i j => IndepFun ((A i).indicator (1 : Ω → ℝ)) ((A j).indicator (1 : Ω → ℝ)) μ :=
    fun _ _ _ _ hij => indepFun_indicator_of_indepSet (hindep hij)

  rw [IndepFun.variance_sum hmem hindepFun]

  apply Finset.sum_le_sum
  intro i _
  exact variance_indicator_le (hA i)

/-- **Divergent total probability makes the expected partial sums diverge.** Let $\mu$ be a
probability measure on $\Omega$, let $A_0, A_1, \dots \subseteq \Omega$ be measurable sets with
$\sum_n \mu(A_n) = \infty$, and let $S_n = \sum_{i<n} 1_{A_i}$. Then $\mathbb{E}[S_n] \to \infty$
as $n \to \infty$.

Here $\mathbb{E}[S_n] = \sum_{i<n} \mu(A_i)$. -/
theorem ES_tendsto_atTop
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hsum : ∑' n, μ (A n) = ⊤) :
    Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop := by
  simp_rw [integral_partialSumIndicators A hA]
  have hnn : ∀ n, 0 ≤ (μ (A n)).toReal := fun _ => ENNReal.toReal_nonneg
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]
  intro h
  have h1 : ∑' n, ENNReal.ofReal ((μ (A n)).toReal) < ⊤ := h.tsum_ofReal_lt_top
  simp_rw [ENNReal.ofReal_toReal (measure_ne_top μ (A _))] at h1
  exact absurd hsum (ne_of_lt h1)

/-- **Monotonicity of the expected partial sums.** Let $\mu$ be a probability measure on $\Omega$,
let $A_0, A_1, \dots \subseteq \Omega$ be measurable sets and let $S_n = \sum_{i<n} 1_{A_i}$. Then
$n \mapsto \mathbb{E}[S_n]$ is nondecreasing.

This holds because $\mathbb{E}[S_n] = \sum_{i<n} \mu(A_i)$ and every summand is nonnegative. -/
theorem ES_mono (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    Monotone (fun n => ∫ ω, partialSumIndicators A n ω ∂μ) := by
  intro m n hmn
  simp_rw [integral_partialSumIndicators A hA]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun _ _ _ => ENNReal.toReal_nonneg)

/-- **The expected partial sums grow by at most one per step.** Let $\mu$ be a probability measure
on $\Omega$, let $A_0, A_1, \dots \subseteq \Omega$ be measurable sets and let
$S_n = \sum_{i<n} 1_{A_i}$. Then $\mathbb{E}[S_{n+1}] - \mathbb{E}[S_n] \le 1$ for every
$n \in \mathbb{N}$.

Indeed the difference equals $\mu(A_n) \le 1$. -/
theorem ES_step_le_one (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    ∫ ω, partialSumIndicators A (n + 1) ω ∂μ - ∫ ω, partialSumIndicators A n ω ∂μ ≤ 1 := by
  simp_rw [integral_partialSumIndicators A hA, Finset.sum_range_succ]
  ring_nf
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ prob_le_one)

/-- **Quadratic subsequence for the pairwise-independent strong law.** Let $\mu$ be a
probability measure on $\Omega$, let $A_0, A_1, \dots$ be subsets of $\Omega$, and write
$S_n = \sum_{i < n} 1_{A_i}$. Assuming $\mathbb{E}[S_n] = \int S_n \, d\mu \to \infty$ as
$n \to \infty$, this is the sequence $\varphi : \mathbb{N} \to \mathbb{N}$ for which
$\varphi(k)$ is the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$.

Because the thresholds grow quadratically, the Chebyshev tail bounds for
$S_{\varphi(k)} / \mathbb{E}[S_{\varphi(k)}]$ are summable. -/
noncomputable def sllnSubseq {A : ℕ → Set Ω}
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop) : ℕ → ℕ :=
  fun k => Nat.find
    ((hES_top.eventually (Filter.eventually_ge_atTop (((k : ℝ) + 1) ^ 2))).exists)

/-- **Lower bound on the expected count along the quadratic subsequence.** Let $\mu$ be a
probability measure on $\Omega$, let $A_0, A_1, \dots$ be subsets of $\Omega$, write
$S_n = \sum_{i < n} 1_{A_i}$, and suppose that $\mathbb{E}[S_n] = \int S_n \, d\mu \to \infty$
as $n \to \infty$. If $\varphi(k)$ is the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$, then
$\mathbb{E}[S_{\varphi(k)}] \ge (k+1)^2$ for every natural number $k$. -/
lemma sllnSubseq_spec {A : ℕ → Set Ω}
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ ∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ := by
  classical
  exact Nat.find_spec
    ((hES_top.eventually (Filter.eventually_ge_atTop (((k : ℝ) + 1) ^ 2))).exists)

/-- **Indices of the quadratic subsequence are positive.** Let $\mu$ be a probability measure
on $\Omega$, let $A_0, A_1, \dots$ be subsets of $\Omega$, write $S_n = \sum_{i < n} 1_{A_i}$,
and suppose that $\mathbb{E}[S_n] = \int S_n \, d\mu \to \infty$ as $n \to \infty$. If
$\varphi(k)$ is the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$, then $\varphi(k) > 0$ for
every natural number $k$.

This holds because $\mathbb{E}[S_0] = 0 < (k+1)^2$. -/
lemma sllnSubseq_pos {A : ℕ → Set Ω}
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (k : ℕ) : 0 < sllnSubseq hES_top k := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have h1 := sllnSubseq_spec hES_top k
  change sllnSubseq hES_top k = 0 at h
  rw [h] at h1
  have h2 : ∫ ω, partialSumIndicators A 0 ω ∂μ = 0 := by simp [partialSumIndicators]
  linarith [show 0 < ((k : ℝ) + 1) ^ 2 from by positivity]

/-- **Upper bound for the expected partial sums along the subsequence.** Let $\mu$ be a probability
measure on $\Omega$, let $A_0, A_1, \dots \subseteq \Omega$ be measurable sets, let
$S_n = \sum_{i<n} 1_{A_i}$, and suppose that $\mathbb{E}[S_n] \to \infty$. For $k \in \mathbb{N}$
let $\varphi(k)$ be the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$. Then
$\mathbb{E}[S_{\varphi(k)}] < (k+1)^2 + 1$ for every $k \in \mathbb{N}$.

This holds because $\mathbb{E}[S_{\varphi(k)-1}] < (k+1)^2$ and the expectation grows by at most
one per step. -/
lemma ES_sllnSubseq_upper_bound {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i))
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (k : ℕ) :
    ∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ < ((k : ℝ) + 1) ^ 2 + 1 := by
  classical
  have hpos : 0 < sllnSubseq hES_top k := sllnSubseq_pos hES_top k
  obtain ⟨m, hm⟩ : ∃ m, sllnSubseq hES_top k = m + 1 :=
    ⟨sllnSubseq hES_top k - 1, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hmin_m : ∫ ω, partialSumIndicators A m ω ∂μ < ((k : ℝ) + 1) ^ 2 :=
    not_le.mp (Nat.find_min _ (by omega : m < sllnSubseq hES_top k))
  rw [hm]; linarith [ES_step_le_one (μ := μ) A hA m]

/-- **The quadratic subsequence is strictly increasing.** Let $\mu$ be a probability measure
on $\Omega$, let $A_0, A_1, \dots$ be measurable subsets of $\Omega$, write
$S_n = \sum_{i < n} 1_{A_i}$, and suppose that $\mathbb{E}[S_n] = \int S_n \, d\mu \to \infty$
as $n \to \infty$. If $\varphi(k)$ is the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$, then
$\varphi : \mathbb{N} \to \mathbb{N}$ is strictly increasing. -/
lemma sllnSubseq_strictMono {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i))
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop) :
    StrictMono (sllnSubseq hES_top) := by
  classical
  intro k k' hkk'
  have hub := ES_sllnSubseq_upper_bound hA hES_top k
  have hthresh : ((k : ℝ) + 1) ^ 2 + 1 ≤ ((k' : ℝ) + 1) ^ 2 := by
    have : (k : ℝ) + 2 ≤ (k' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkk' 1
    nlinarith
  have hlt : ∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ <
      ((k' : ℝ) + 1) ^ 2 := by linarith
  by_contra hle
  push Not at hle
  have h_mono := ES_mono (μ := μ) A hA hle
  have h_spec := sllnSubseq_spec hES_top k'
  linarith

/-- **The expected partial sums along the subsequence are positive.** Let $\mu$ be a probability
measure on $\Omega$, let $A_0, A_1, \dots \subseteq \Omega$, let $S_n = \sum_{i<n} 1_{A_i}$, and
suppose that $\mathbb{E}[S_n] \to \infty$. For $k \in \mathbb{N}$ let $\varphi(k)$ be the least $n$
with $\mathbb{E}[S_n] \ge (k+1)^2$. Then $\mathbb{E}[S_{\varphi(k)}] > 0$ for every
$k \in \mathbb{N}$.

Indeed $\mathbb{E}[S_{\varphi(k)}] \ge (k+1)^2 > 0$. -/
lemma ES_sllnSubseq_pos {A : ℕ → Set Ω}
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (k : ℕ) :
    0 < ∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ := by
  have h := sllnSubseq_spec hES_top k
  have : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  linarith

/-- **Partial sums of indicators are square-integrable.** Let $\mu$ be a probability measure and
let $A_0, A_1, \dots$ be measurable sets. For every $n$, the partial sum
$S_n = \sum_{i < n} 1_{A_i}$ lies in $L^2(\mu)$. -/
lemma memLp_partialSumIndicators (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MemLp (partialSumIndicators A n) 2 μ := by
  rw [partialSumIndicators_eq]
  exact memLp_finsetSum' _ (fun i _ => memLp_indicator_one (hA i))

/-- **Almost sure convergence from shrinking tail bounds.** Let $\mu$ be a probability measure on
$\Omega$, let $f_k : \Omega \to \mathbb{R}$ for $k \in \mathbb{N}$, and let $a \in \mathbb{R}$.
Suppose that for every $m \in \mathbb{N}$, for $\mu$-almost every $\omega$, we have
$|f_k(\omega) - a| < 1/(m+1)$ for all sufficiently large $k$. Then for $\mu$-almost every
$\omega$, $f_k(\omega) \to a$ as $k \to \infty$. -/
lemma ae_tendsto_of_ae_eventually_abs_sub_lt
    {f : ℕ → Ω → ℝ} {a : ℝ}
    (h : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ k in Filter.atTop, |f k ω - a| < 1 / ((m : ℝ) + 1)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => f k ω) Filter.atTop (nhds a) := by
  have h' : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k in Filter.atTop, |f k ω - a| < 1 / ((m : ℝ) + 1) := by
    rwa [ae_all_iff]
  filter_upwards [h'] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : (0:ℝ) < (m : ℝ) + 1 := by positivity
  have hm1 : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  obtain ⟨N, hN⟩ := (hω m).exists_forall_of_atTop
  exact ⟨N, fun n hn => lt_trans (by rw [Real.dist_eq]; exact hN n hn) hm1⟩

/-- **Chebyshev bound along the subsequence.** Let $\mu$ be a probability measure on $\Omega$, let
$A_0, A_1, \dots \subseteq \Omega$ be pairwise independent measurable sets, let
$S_n = \sum_{i<n} 1_{A_i}$, and suppose that $\mathbb{E}[S_n] \to \infty$. For $k \in \mathbb{N}$
let $\varphi(k)$ be the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$. Then for every
$\varepsilon > 0$ and every $k \in \mathbb{N}$, the probability of the set of $\omega$ with
$|S_{\varphi(k)}(\omega)/\mathbb{E}[S_{\varphi(k)}] - 1| \ge \varepsilon$ is at most
$1/(\varepsilon^2 (k+1)^2)$.

These bounds are summable in $k$, which gives almost sure convergence along the subsequence. -/
lemma chebyshev_subseq_bound
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hindep : Pairwise fun i j => IndepSet (A i) (A j) μ)
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    μ {ω | ε ≤ |partialSumIndicators A (sllnSubseq hES_top k) ω /
            (∫ ω', partialSumIndicators A (sllnSubseq hES_top k) ω' ∂μ) - 1|} ≤
    ENNReal.ofReal (1 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
  set n := sllnSubseq hES_top k with hn_def
  set ESn := ∫ ω', partialSumIndicators A n ω' ∂μ with hESn_def
  have hESn_pos : 0 < ESn := ES_sllnSubseq_pos hES_top k
  have hESn_sq : ((k : ℝ) + 1) ^ 2 ≤ ESn := sllnSubseq_spec hES_top k
  have hsub : {ω | ε ≤ |partialSumIndicators A n ω / ESn - 1|} ⊆
      {ω | ε * ESn ≤ |partialSumIndicators A n ω - ESn|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have key : partialSumIndicators A n ω / ESn - 1 =
        (partialSumIndicators A n ω - ESn) / ESn := by
      field_simp
    rw [key, abs_div, abs_of_pos hESn_pos] at hω
    have h1 : ε ≤ |partialSumIndicators A n ω - ESn| / ESn := hω
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_right h1 hESn_pos.le)
      (div_mul_cancel₀ _ (ne_of_gt hESn_pos))
  have hc_pos : 0 < ε * ESn := mul_pos hε hESn_pos
  have hmemLp : MemLp (partialSumIndicators A n) 2 μ := memLp_partialSumIndicators A hA n
  have hcheb := meas_ge_le_variance_div_sq hmemLp hc_pos
  have hvar := variance_partialSumIndicators_le A hA hindep n
  calc μ {ω | ε ≤ |partialSumIndicators A n ω / ESn - 1|}
      ≤ μ {ω | ε * ESn ≤ |partialSumIndicators A n ω -
          ∫ x, partialSumIndicators A n x ∂μ|} := by
        apply measure_mono hsub
    _ ≤ ENNReal.ofReal (variance (partialSumIndicators A n) μ / (ε * ESn) ^ 2) := hcheb
    _ ≤ ENNReal.ofReal (ESn / (ε * ESn) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_right hvar (by positivity)
    _ = ENNReal.ofReal (1 / (ε ^ 2 * ESn)) := by
        congr 1
        have hESn_ne : ESn ≠ 0 := ne_of_gt hESn_pos
        have hε_ne : ε ≠ 0 := ne_of_gt hε
        field_simp
    _ ≤ ENNReal.ofReal (1 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hESn_sq (by positivity)

/-- **Summable deviation probabilities along the quadratic subsequence.** Let $\mu$ be a
probability measure on $\Omega$, let $A_0, A_1, \dots$ be pairwise independent measurable
subsets of $\Omega$, write $S_n = \sum_{i < n} 1_{A_i}$, and suppose that
$\mathbb{E}[S_n] = \int S_n \, d\mu \to \infty$ as $n \to \infty$. Let $\varphi(k)$ be the least
$n$ with $\mathbb{E}[S_n] \ge (k+1)^2$. Then for every real $\varepsilon > 0$, the sum over
$k \in \mathbb{N}$ of the probabilities
$\mu\{\omega : |S_{\varphi(k)}(\omega) / \mathbb{E}[S_{\varphi(k)}] - 1| \ge \varepsilon\}$
is finite.

By Chebyshev's inequality the $k$-th term is at most $1/(\varepsilon^2 (k+1)^2)$; this is the
Borel–Cantelli input along the subsequence. -/
lemma summable_chebyshev_subseq
    (A : ℕ → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hindep : Pairwise fun i j => IndepSet (A i) (A j) μ)
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∑' k, μ {ω | ε ≤ |partialSumIndicators A (sllnSubseq hES_top k) ω /
            (∫ ω', partialSumIndicators A (sllnSubseq hES_top k) ω' ∂μ) - 1|} ≠ ⊤ := by
  apply ne_top_of_le_ne_top
  · have : ∑' (k : ℕ), ENNReal.ofReal (1 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) < ⊤ := by
      have hsumm : Summable (fun k : ℕ => 1 / (ε ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
        have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          have h2 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
          have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) =
              (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) ∘ (· + 1) := by
            ext n; simp only [Function.comp, one_div]; push_cast; ring
          rw [heq]
          exact h2.comp_injective (fun a b hab => by omega)
        exact (Summable.mul_left (1 / ε ^ 2) hshift).congr (fun k => by
          have hε2 : ε ^ 2 ≠ 0 := by positivity
          have hk : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp)
      exact hsumm.tsum_ofReal_lt_top
    exact this.ne
  · exact ENNReal.tsum_le_tsum (fun k =>
      chebyshev_subseq_bound A hA hindep hES_top ε hε k)

/-- **Partial sums of indicators are nondecreasing.** For sets $A_0, A_1, \dots$ and every
$\omega \in \Omega$, the map $n \mapsto S_n(\omega)$, where $S_n = \sum_{i < n} 1_{A_i}$, is
nondecreasing. -/
lemma partialSumIndicators_mono (A : ℕ → Set Ω) (ω : Ω) :
    Monotone (fun n => partialSumIndicators A n ω) := by
  intro m n hmn
  simp only [partialSumIndicators]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intro i _ _
  exact Set.indicator_nonneg (fun _ _ => one_pos.le) ω

/-- **Partial sums of indicators are nonnegative.** For sets $A_0, A_1, \dots$, every $n$ and every
$\omega \in \Omega$, the partial sum $S_n(\omega) = \sum_{i < n} 1_{A_i}(\omega)$ satisfies
$S_n(\omega) \ge 0$. -/
lemma partialSumIndicators_nonneg (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    0 ≤ partialSumIndicators A n ω := by
  simp only [partialSumIndicators]
  apply Finset.sum_nonneg
  intro i _
  exact Set.indicator_nonneg (fun _ _ => one_pos.le) ω

/-- **Bracketing by a strictly increasing sequence.** Let $\varphi : \mathbb{N} \to \mathbb{N}$ be
strictly increasing and let $n \ge \varphi(0)$. Then there is $k \in \mathbb{N}$ with
$\varphi(k) \le n < \varphi(k+1)$.

This is used to sandwich a general index $n$ between two consecutive subsequence indices. -/
lemma exists_bracket_of_strictMono (φ : ℕ → ℕ) (hφ : StrictMono φ) (n : ℕ) (hn : φ 0 ≤ n) :
    ∃ k, φ k ≤ n ∧ n < φ (k + 1) := by
  have hid : ∀ k, k ≤ φ k := StrictMono.id_le hφ
  have hex : ∃ k, n < φ (k + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_of_le le_rfl) (hid (n + 1))⟩
  set k := Nat.find hex with hk_def
  have hk_spec : n < φ (k + 1) := Nat.find_spec hex
  refine ⟨k, ?_, hk_spec⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0]; exact hn
  · have hk_pred : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
    have hmm := Nat.find_min hex hk_pred
    push Not at hmm
    have hkk : k - 1 + 1 = k := Nat.succ_pred_eq_of_pos hk_pos
    rwa [hkk] at hmm

/-- **Ratios of consecutive subsequence expectations tend to one.** Let $\mu$ be a probability
measure on $\Omega$, let $A_0, A_1, \dots \subseteq \Omega$ be measurable sets, let
$S_n = \sum_{i<n} 1_{A_i}$, and suppose that $\mathbb{E}[S_n] \to \infty$. For $k \in \mathbb{N}$
let $\varphi(k)$ be the least $n$ with $\mathbb{E}[S_n] \ge (k+1)^2$. Then
$\mathbb{E}[S_{\varphi(k+1)}] / \mathbb{E}[S_{\varphi(k)}] \to 1$ as $k \to \infty$.

This slow growth lets the proof of the pairwise-independent strong law pass from the subsequence
to the full sequence. -/
lemma ES_subseq_ratio_tendsto_one {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i))
    (hES_top : Filter.Tendsto (fun n => ∫ ω, partialSumIndicators A n ω ∂μ)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k => (∫ ω, partialSumIndicators A (sllnSubseq hES_top (k + 1)) ω ∂μ) /
                (∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  set a := ∫ ω, partialSumIndicators A (sllnSubseq hES_top (k + 1)) ω ∂μ
  set b := ∫ ω, partialSumIndicators A (sllnSubseq hES_top k) ω ∂μ
  have hb_pos : 0 < b := ES_sllnSubseq_pos hES_top k
  have ha_pos : 0 < a := ES_sllnSubseq_pos hES_top (k + 1)
  have hb_sq : ((k : ℝ) + 1) ^ 2 ≤ b := sllnSubseq_spec hES_top k
  have ha_ub : a < ((k : ℝ) + 1 + 1) ^ 2 + 1 := by
    have := ES_sllnSubseq_upper_bound hA hES_top (k + 1)
    push_cast at this; linarith
  have hab : b ≤ a := ES_mono (μ := μ) A hA (le_of_lt (sllnSubseq_strictMono hA hES_top (Nat.lt_succ_of_le le_rfl)))
  have h_ge_one : 1 ≤ a / b := le_div_iff₀ hb_pos |>.mpr (by linarith)
  rw [abs_of_nonneg (by linarith)]
  have h_step : a / b - 1 = (a - b) / b := by
    rw [div_sub_one (ne_of_gt hb_pos)]
  rw [h_step]
  have h_diff : a - b < 2 * (k : ℝ) + 4 := by
    have hb_lb := sllnSubseq_spec hES_top k
    have : a < ((k : ℝ) + 2) ^ 2 + 1 := by linarith
    nlinarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc (a - b) / b ≤ (a - b) / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hb_sq
    _ < (2 * (k : ℝ) + 4) / ((k : ℝ) + 1) ^ 2 :=
        div_lt_div_of_pos_right h_diff (by positivity)
    _ ≤ 4 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2) hk1_pos]
        nlinarith [sq_nonneg ((k : ℝ) + 1)]
    _ < ε := by
        rw [div_lt_iff₀ hk1_pos]
        have hK1 : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hK2 : 4 < (K : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hK
        nlinarith

/-- **Pairwise-independent strong law for indicator sums.** Let $A_1, A_2, \dots$ be pairwise
independent events in a probability space with $\sum_n P(A_n) = \infty$, and write
$S_n = \sum_{i=1}^n 1_{A_i}$. Then almost surely $S_n / E[S_n] \to 1$ as $n \to \infty$, where
$E[S_n] = \sum_{i=1}^n P(A_i)$.

Source: Lecture 9. -/
theorem pairwise_indep_slln
    {A : ℕ → Set Ω}
    (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_indep : Pairwise fun i j => IndepSet (A i) (A j) μ)
    (hA_sum : ∑' n, μ (A n) = ⊤) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => (∑ i ∈ Finset.range n, (A i).indicator (1 : Ω → ℝ) ω) /
                (∑ i ∈ Finset.range n, (μ (A i)).toReal))
      Filter.atTop (nhds 1) := by
  suffices h : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n => partialSumIndicators A n ω /
                ∫ ω', partialSumIndicators A n ω' ∂μ)
      Filter.atTop (nhds 1) by
    filter_upwards [h] with ω hω
    simp_rw [integral_partialSumIndicators A hA_meas] at hω
    exact hω
  have hES_top := ES_tendsto_atTop A hA_meas hA_sum
  have hES_mono := ES_mono (μ := μ) A hA_meas
  set φ := sllnSubseq hES_top
  have hφ_strict : StrictMono φ := sllnSubseq_strictMono hA_meas hES_top
  have hES_φ_pos : ∀ k, 0 < ∫ ω', partialSumIndicators A (φ k) ω' ∂μ :=
    fun k => ES_sllnSubseq_pos hES_top k
  have hρ := ES_subseq_ratio_tendsto_one hA_meas hES_top
  have hφ_ae : ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun k => partialSumIndicators A (φ k) ω /
                ∫ ω', partialSumIndicators A (φ k) ω' ∂μ)
      Filter.atTop (nhds 1) := by
    apply ae_tendsto_of_ae_eventually_abs_sub_lt
    intro m
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hfin := summable_chebyshev_subseq A hA_meas hA_indep hES_top _ hε
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    exact hω.mono (fun k hk => not_le.mp hk)
  filter_upwards [hφ_ae] with ω hω_subseq
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 4) (1 / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ε4 : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hω_subseq) δ hδ_pos
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hρ) δ hδ_pos
  set K := max K₁ K₂
  refine ⟨φ K, fun n hn => ?_⟩
  have hn0 : φ 0 ≤ n := le_trans (hφ_strict.monotone (Nat.zero_le K)) hn
  obtain ⟨k, hk_lb, hk_ub⟩ := exists_bracket_of_strictMono φ hφ_strict n hn0
  have hk_ge : K ≤ k := by
    by_contra hlt; push Not at hlt
    exact absurd (lt_of_lt_of_le hk_ub (hφ_strict.monotone hlt)) (not_lt.mpr hn)
  have h_rk : |partialSumIndicators A (φ k) ω /
      (∫ ω', partialSumIndicators A (φ k) ω' ∂μ) - 1| < δ := by
    rw [← Real.dist_eq]; exact hK₁ k (le_trans (le_max_left _ _) hk_ge)
  have h_rk1 : |partialSumIndicators A (φ (k + 1)) ω /
      (∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ) - 1| < δ := by
    rw [← Real.dist_eq]; exact hK₁ (k + 1) (by omega)
  have h_ρk : |(∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ) /
      (∫ ω', partialSumIndicators A (φ k) ω' ∂μ) - 1| < δ := by
    rw [← Real.dist_eq]; exact hK₂ k (le_trans (le_max_right _ _) hk_ge)
  have hEφk := hES_φ_pos k
  have hEφk1 := hES_φ_pos (k + 1)
  have hEn : 0 < ∫ ω', partialSumIndicators A n ω' ∂μ :=
    lt_of_lt_of_le hEφk (hES_mono hk_lb)
  have hSn_lb := partialSumIndicators_mono A ω hk_lb
  have hSn_ub := partialSumIndicators_mono A ω (le_of_lt hk_ub)
  have hEn_lb : ∫ ω', partialSumIndicators A (φ k) ω' ∂μ ≤
      ∫ ω', partialSumIndicators A n ω' ∂μ := hES_mono hk_lb
  have hEn_ub : ∫ ω', partialSumIndicators A n ω' ∂μ ≤
      ∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ := hES_mono (le_of_lt hk_ub)
  have hSφk_nn := partialSumIndicators_nonneg A (φ k) ω
  have hSn_nn := partialSumIndicators_nonneg A n ω
  set r₀ := partialSumIndicators A (φ k) ω / (∫ ω', partialSumIndicators A (φ k) ω' ∂μ)
  set r₁ := partialSumIndicators A (φ (k + 1)) ω / (∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ)
  set ρ := (∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ) / (∫ ω', partialSumIndicators A (φ k) ω' ∂μ)
  have hρ_pos : 0 < ρ := div_pos hEφk1 hEφk
  have hub_eq : partialSumIndicators A (φ (k + 1)) ω /
      (∫ ω', partialSumIndicators A (φ k) ω' ∂μ) = r₁ * ρ := by
    simp only [r₁, ρ]; field_simp
  have hlb_eq : partialSumIndicators A (φ k) ω /
      (∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ) = r₀ / ρ := by
    simp only [r₀, ρ]; field_simp
  have h_lower : r₀ / ρ ≤
      partialSumIndicators A n ω / (∫ ω', partialSumIndicators A n ω' ∂μ) := by
    rw [← hlb_eq]
    calc partialSumIndicators A (φ k) ω / (∫ ω', partialSumIndicators A (φ (k + 1)) ω' ∂μ)
        ≤ partialSumIndicators A (φ k) ω / (∫ ω', partialSumIndicators A n ω' ∂μ) :=
          div_le_div_of_nonneg_left hSφk_nn hEn hEn_ub
      _ ≤ partialSumIndicators A n ω / (∫ ω', partialSumIndicators A n ω' ∂μ) :=
          div_le_div_of_nonneg_right hSn_lb hEn.le
  have h_upper : partialSumIndicators A n ω /
      (∫ ω', partialSumIndicators A n ω' ∂μ) ≤ r₁ * ρ := by
    rw [← hub_eq]
    calc partialSumIndicators A n ω / (∫ ω', partialSumIndicators A n ω' ∂μ)
        ≤ partialSumIndicators A n ω / (∫ ω', partialSumIndicators A (φ k) ω' ∂μ) :=
          div_le_div_of_nonneg_left hSn_nn hEφk hEn_lb
      _ ≤ partialSumIndicators A (φ (k + 1)) ω / (∫ ω', partialSumIndicators A (φ k) ω' ∂μ) :=
          div_le_div_of_nonneg_right hSn_ub hEφk.le
  rw [Real.dist_eq]
  have hub_bound : |r₁ * ρ - 1| < ε := by
    have heq : r₁ * ρ - 1 = (r₁ - 1) * (ρ - 1) + (r₁ - 1) + (ρ - 1) := by ring
    rw [heq]
    have hδ_sq_bound : δ ^ 2 + 2 * δ < ε := by nlinarith [sq_nonneg (δ - 1/2)]
    calc |(r₁ - 1) * (ρ - 1) + (r₁ - 1) + (ρ - 1)|
        ≤ |(r₁ - 1) * (ρ - 1) + (r₁ - 1)| + |ρ - 1| := abs_add_le _ _
      _ ≤ (|(r₁ - 1) * (ρ - 1)| + |r₁ - 1|) + |ρ - 1| := by
          gcongr; exact abs_add_le _ _
      _ = |r₁ - 1| * |ρ - 1| + |r₁ - 1| + |ρ - 1| := by rw [abs_mul]
      _ < δ * δ + δ + δ := by
          have h1 : |r₁ - 1| * |ρ - 1| < δ * δ :=
            mul_lt_mul'' h_rk1 h_ρk (abs_nonneg _) (abs_nonneg _)
          linarith
      _ = δ ^ 2 + 2 * δ := by ring
      _ < ε := hδ_sq_bound
  have hlb_bound : |r₀ / ρ - 1| < ε := by
    have hρ_lb : 1 / 2 < ρ := by
      have := (abs_sub_lt_iff.mp h_ρk).2; linarith
    have h_eq : r₀ / ρ - 1 = (r₀ - ρ) / ρ := by
      rw [div_sub_one (ne_of_gt hρ_pos)]
    rw [h_eq, abs_div, abs_of_pos hρ_pos]
    have h_num : |r₀ - ρ| < 2 * δ := by
      have h1 : |r₀ - ρ| = |(r₀ - 1) - (ρ - 1)| := by ring_nf
      rw [h1]; exact (abs_sub _ _).trans_lt (by linarith)
    calc |r₀ - ρ| / ρ < 2 * δ / ρ :=
          div_lt_div_of_pos_right h_num hρ_pos
      _ ≤ 2 * δ / (1 / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (le_of_lt hρ_lb)
      _ = 4 * δ := by ring
      _ ≤ ε := by linarith
  set q := partialSumIndicators A n ω / (∫ ω', partialSumIndicators A n ω' ∂μ) with hq_def
  have hq_lb : 1 - ε < q := by
    have := (abs_sub_lt_iff.mp hlb_bound).2
    linarith
  have hq_ub : q < 1 + ε := by
    have := (abs_sub_lt_iff.mp hub_bound).1
    linarith
  rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

end ProbabilityTheory

end
