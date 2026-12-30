/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.Probability.Quantile

/-!
# Order statistics as confidence intervals for a quantile

Draw $X_1, \dots, X_n$ independently, and sort them: $X_{(1)} \le \dots \le X_{(n)}$, counted with
multiplicity. For a number $q$, how often do two of the sorted values bracket $q$? Write
$B(n, p)_{[j, k)} = \sum_{j \le m < k} \binom{n}{m} p^m (1 - p)^{n - m}$, the probability that a
binomial count with $n$ trials and success probability $p$ lies in $\{j, \dots, k - 1\}$; it is $0$
when $j = k$.

* `orderStatistic_lt_iff`: for real values $x_1, \dots, x_n$, a real $t$ and $1 \le k \le n$,
  $x_{(k)} < t$ exactly when at least $k$ of the values are below $t$.
* `measureReal_orderStatistic_lt`: for independent measurable $X_1, \dots, X_n$ with
  $P(X_m < x) = p$ for every $m$, and $1 \le k \le n$, $P(X_{(k)} < x)$ is the probability that a
  binomial count with $n$ trials and success probability $p$ is at least $k$.
* `measureReal_interval_eq`: for independent measurable $X_1, \dots, X_n$ on a probability space
  with $P(X_m \le q) = p$ for every $m$, and $1 \le j \le k \le n$,
  $P(X_{(j)} \le q < X_{(k)}) = B(n, p)_{[j, k)}$.
* `le_measureReal_interval`: for independent measurable $X_1, \dots, X_n$ on a probability space,
  each with the law $\nu$, $0 < u < 1$, $q$ the quantile of $\nu$ at the level $u$ and
  $1 \le j \le k \le n$, $P(X_{(j)} \le q \le X_{(k)}) \ge B(n, u)_{[j, k)}$.

**Reading.** For independent draws of one law, the smallest and the largest of $5$ draws contain its
median with probability at least $15/16$, and the second smallest and the second largest of $10$
draws with probability at least $501/512$, whatever the law; for $5$ independent draws with
$P(X_m \le q) = 1/2$, the half-open interval from the smallest to the largest contains $q$ with
probability exactly $15/16$ (tests).

## References

* W. R. Thompson, *On confidence ranges for the median and other expectation distributions for
  populations of unknown distribution form*, Annals of Mathematical Statistics 7 (1936).
* H. Scheffé and J. W. Tukey, *Non-parametric estimation. I. Validation of order statistics*, Annals
  of Mathematical Statistics 16 (1945).
* H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley (2003).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.QuantileInterval

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.Measurement

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **For real values $x_1, \dots, x_n$, a real $t$ and $1 \le k \le n$, the $k$-th smallest value
is below $t$ exactly when at least $k$ of the values are below $t$.** Let $x_1, \dots, x_n$ be real
numbers, $x_{(1)} \le \dots \le x_{(n)}$ the same numbers in nondecreasing order, $t$ a real number
and $1 \le k \le n$. Then $x_{(k)} < t$ if and only if at least $k$ of the values $x_m$ are below
$t$.

Source: derived here, as the strict form of the count criterion of the order statistics. -/
theorem orderStatistic_lt_iff (x : Fin n → ℝ) (l : Fin n) (t : ℝ) :
    orderStatistic x l < t ↔ (l : ℕ) + 1 ≤ #{j | x j < t} := by
  have hcard : #{j | x j < t} = #{j | orderStatistic x j < t} :=
    Finset.card_equiv (Tuple.sort x).symm fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [orderStatistic, Equiv.apply_symm_apply]
  rw [hcard, Nat.succ_le_iff]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (monotone_orderStatistic x)).symm

/-- **For independent measurable $X_1, \dots, X_n$ with $P(X_m < x) = p$ for every $m$, and
$1 \le k \le n$, the $k$-th smallest value is below $x$ with the probability that a binomial count
with $n$ trials and success probability $p$ is at least $k$.** Let $X_1, \dots, X_n$ be independent
measurable real random variables on a measure space, which their independence makes a probability
space or the zero measure, $x$ and $p$ real numbers with $P(X_m < x) = p$ for every $m$, and
$1 \le k \le n$. Then
$$P(X_{(k)} < x) = \sum_{k \le m \le n} \binom{n}{m} p^m (1 - p)^{n - m}.$$

Source: derived here, as the strict form of the law of an order statistic; the law of an order
statistic is that of H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley (2003). -/
theorem measureReal_orderStatistic_lt {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) {x p : ℝ} (hp : ∀ j, μ.real {ω | X j ω < x} = p) (l : Fin n) :
    μ.real {ω | orderStatistic (fun j => X j ω) l < x} = binomTail n ((l : ℕ) + 1) p := by
  have hE : ∀ j, MeasurableSet {ω | X j ω < x} := fun j =>
    measurableSet_lt (hX j) measurable_const
  have hS : iIndepSet (fun j => {ω | X j ω < x}) μ := by
    rw [iIndepSet_iff_meas_biInter hE]
    intro s
    exact hind.measure_inter_preimage_eq_mul s (sets := fun _ => Set.Iio x)
      (fun _ _ => measurableSet_Iio)
  rw [← hS.measureReal_le_ncard hE hp ((l : ℕ) + 1)]
  congr 1
  ext ω
  have hset : ({j | X j ω < x} : Set (Fin n)) = ↑(univ.filter fun j => X j ω < x) := by
    ext j
    simp
  simp only [Set.mem_ofPred_eq, orderStatistic_lt_iff]
  rw [hset, Set.ncard_coe_finset]

-- The order statistic of the random values is measurable.
private theorem measurable_orderStatistic_comp {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (i : Fin n) : Measurable fun ω => orderStatistic (fun j => X j ω) i :=
  (measurable_orderStatistic i).comp (measurable_pi_iff.2 hX)

-- The binomial tail at `a + 1` minus the tail at `b + 1` is the sum of the masses from `a + 1` to
-- `b`.
private theorem binomTail_sub_binomTail {a b : ℕ} (hab : a ≤ b) (hb : b < n) (p : ℝ) :
    binomTail n (a + 1) p - binomTail n (b + 1) p =
      ∑ i ∈ Ico (a + 1) (b + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
  have h := Finset.sum_Ico_consecutive (fun i => (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i))
    (show a + 1 ≤ b + 1 by omega) (show b + 1 ≤ n + 1 by omega)
  rw [binomTail, binomTail, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc, ← h]
  ring

/-- **For independent measurable $X_1, \dots, X_n$ on a probability space with $P(X_m \le q) = p$
for every $m$, and $1 \le j \le k \le n$, $P(X_{(j)} \le q < X_{(k)})$ is the probability that a
binomial count with $n$ trials and success probability $p$ lies in $\{j, \dots, k - 1\}$.** Let
$X_1, \dots, X_n$ be independent measurable real random variables on a probability space, $q$ and
$p$ real numbers with $P(X_m \le q) = p$ for every $m$, and $1 \le j \le k \le n$. Then
$$P(X_{(j)} \le q < X_{(k)}) = \sum_{j \le m < k} \binom{n}{m} p^m (1 - p)^{n - m}.$$
No continuity is assumed. For $j = k$ the interval and the sum are empty, and both sides are $0$.

Source: in substance, for the median, W. R. Thompson, *On confidence ranges for the median and other
expectation distributions for populations of unknown distribution form*, Annals of Mathematical
Statistics 7 (1936); H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., Wiley (2003).
Derived here: the statement for every point $q$ with $P(X_m \le q) = p$. -/
theorem measureReal_interval_eq [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {q p : ℝ}
    (hp : ∀ j, μ.real {ω | X j ω ≤ q} = p) {a b : Fin n} (hab : a ≤ b) :
    μ.real {ω | orderStatistic (fun j => X j ω) a ≤ q ∧ q < orderStatistic (fun j => X j ω) b} =
      ∑ m ∈ Ico ((a : ℕ) + 1) ((b : ℕ) + 1), (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) := by
  have hsub : {ω | orderStatistic (fun j => X j ω) b ≤ q} ⊆
      {ω | orderStatistic (fun j => X j ω) a ≤ q} := fun ω h =>
    le_trans (monotone_orderStatistic (fun j => X j ω) hab) h
  have hset : {ω | orderStatistic (fun j => X j ω) a ≤ q ∧ q < orderStatistic (fun j => X j ω) b} =
      {ω | orderStatistic (fun j => X j ω) a ≤ q} \
        {ω | orderStatistic (fun j => X j ω) b ≤ q} := by
    ext ω
    simp [not_le]
  rw [hset, measureReal_sdiff hsub (measurableSet_le (measurable_orderStatistic_comp hX b)
      measurable_const), measureReal_orderStatistic_le hX hind hp,
    measureReal_orderStatistic_le hX hind hp]
  exact binomTail_sub_binomTail (Fin.le_iff_val_le_val.1 hab) b.isLt p

-- At the quantile `q` of level `u`, the law gives the open half-line below `q` at most `u`.
private theorem measureReal_Iio_cdfQuantile_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) : ν.real (Set.Iio (cdfQuantile ν u)) ≤ u := by
  set q := cdfQuantile ν u
  have hlt : ∀ x, x < q → cdf ν x < u := fun x hx => by
    by_contra h
    exact absurd ((cdfQuantile_le_iff ν hu).2 (not_lt.1 h)) (not_le.2 hx)
  set s : ℕ → Set ℝ := fun k => Set.Iic (q - 1 / ((k : ℝ) + 1)) with hs
  have hmono : Monotone s := fun k l hkl => Set.Iic_subset_Iic.2 (by
    have : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have := one_div_le_one_div_of_le (by positivity) this
    linarith)
  have hU : (⋃ k, s k) = Set.Iio q := by
    ext x
    simp only [Set.mem_iUnion, hs, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨k, hk⟩
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨k, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hU] at ht
  have hle : ν (Set.Iio q) ≤ ENNReal.ofReal u := by
    refine le_of_tendsto' ht fun k => ?_
    change ν (Set.Iic (q - 1 / ((k : ℝ) + 1))) ≤ _
    rw [← ofReal_cdf]
    exact ENNReal.ofReal_le_ofReal (hlt _ (by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith)).le
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hu.1.le hle

/-- **For independent measurable $X_1, \dots, X_n$ on a probability space, each with the law $\nu$,
$0 < u < 1$ and $q$ the quantile of $\nu$ at the level $u$, the closed interval from $X_{(j)}$ to
$X_{(k)}$, $1 \le j \le k \le n$, contains $q$ with probability at least that of a binomial count
with $n$ trials and success probability $u$ in $\{j, \dots, k - 1\}$.** Let $X_1, \dots, X_n$ be
independent measurable real random variables on a probability space, each with the law $\nu$, a
probability measure on $\mathbb{R}$. Let $0 < u < 1$, let $q$ be the least real number with
$\nu((-\infty, q]) \ge u$, and let $1 \le j \le k \le n$. Then
$$P(X_{(j)} \le q \le X_{(k)}) \ge \sum_{j \le m < k} \binom{n}{m} u^m (1 - u)^{n - m}.$$
For $j = k$ the sum is $0$.

Source: in substance, for the median, W. R. Thompson, *On confidence ranges for the median and other
expectation distributions for populations of unknown distribution form*, Annals of Mathematical
Statistics 7 (1936); in substance, that the closed interval keeps at least this probability for laws
with atoms, H. Scheffé and J. W. Tukey, *Non-parametric estimation. I. Validation of order
statistics*, Annals of Mathematical Statistics 16 (1945); H. A. David and H. N. Nagaraja, *Order
Statistics*, 3rd ed., Wiley (2003). Derived here: the statement at every level $u$. -/
theorem le_measureReal_interval [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlaw : ∀ j, μ.map (X j) = ν) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) {a b : Fin n} (hab : a ≤ b) :
    ∑ m ∈ Ico ((a : ℕ) + 1) ((b : ℕ) + 1), (n.choose m : ℝ) * u ^ m * (1 - u) ^ (n - m) ≤
      μ.real {ω | orderStatistic (fun j => X j ω) a ≤ cdfQuantile ν u ∧
        cdfQuantile ν u ≤ orderStatistic (fun j => X j ω) b} := by
  set q := cdfQuantile ν u
  have hF : ∀ j, μ.real {ω | X j ω ≤ q} = cdf ν q := fun j => by
    rw [cdf_eq_real, ← hlaw j, map_measureReal_apply (hX j) measurableSet_Iic]
    rfl
  have hG : ∀ j, μ.real {ω | X j ω < q} = ν.real (Set.Iio q) := fun j => by
    rw [← hlaw j, map_measureReal_apply (hX j) measurableSet_Iio]
    rfl
  have hsub : {ω | orderStatistic (fun j => X j ω) b < q} ⊆
      {ω | orderStatistic (fun j => X j ω) a ≤ q} := fun ω h =>
    le_trans (monotone_orderStatistic (fun j => X j ω) hab) (le_of_lt h)
  have hset : {ω | orderStatistic (fun j => X j ω) a ≤ q ∧ q ≤ orderStatistic (fun j => X j ω) b} =
      {ω | orderStatistic (fun j => X j ω) a ≤ q} \
        {ω | orderStatistic (fun j => X j ω) b < q} := by
    ext ω
    simp [not_lt]
  rw [hset, measureReal_sdiff hsub (measurableSet_lt (measurable_orderStatistic_comp hX b)
      measurable_const), measureReal_orderStatistic_le hX hind hF,
    measureReal_orderStatistic_lt hX hind hG,
    ← binomTail_sub_binomTail (Fin.le_iff_val_le_val.1 hab) b.isLt u]
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
  have hF01 : cdf ν q ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg ν q, cdf_le_one ν q⟩
  have hG01 : ν.real (Set.Iio q) ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have h1 := monotoneOn_binomTail n ((a : ℕ) + 1) hu01 hF01 (cdfQuantile_mem ν hu)
  have h2 := monotoneOn_binomTail n ((b : ℕ) + 1) hG01 hu01 (measureReal_Iio_cdfQuantile_le hu)
  linarith

end MathlibExt.Probability.Statistics.QuantileInterval
