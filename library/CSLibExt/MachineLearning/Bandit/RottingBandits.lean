/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Rotting bandits

In a rotting bandit an arm wears out when it is played: the mean reward of its $s$-th play does not
increase with $s$, as for an advertisement shown again and again. Averages over all the past
observations of an arm are then too optimistic. For rewards in $[0, 1]$, independent along each arm,
a learner that uses, for each arm, the smallest upper confidence bound over the windows of its last
observations has regret at most $K + 2\sqrt{2Kn\log n} + 2K/n$ over $n$ rounds with $K$ arms,
against every allocation of the $n$ plays, in particular the best one for the true means. The bound
is the same whether the means decrease or are constant.

## Statements

* `rotting_bandit_regret_le`: the bound on the regret.

## Proof

* **Good event.** By Hoeffding's inequality for independent variables with different means, every
  average of a window of $h$ consecutive observations of an arm is within $\sqrt{2\log n/h}$ of
  the average of their means, except with probability at most $2K/n^2$; the regret is always at
  most $n$.
* **Optimism.** On the good event the index of an arm is at least the mean of its next play, since
  the average of a nonincreasing sequence over the last $h$ terms is at least the next term. With
  $\mu^+$ the largest mean of the next play of an arm after the $n$ rounds, the played arm always
  has index at least $\mu^+$.
* **Comparison.** Every value that the allocation takes and the learner does not is at most
  $\mu^+$, and the numbers of missed and of extra plays are equal, so the regret is at most the
  sum, over the extra plays of the learner, of $\mu^+$ minus their mean.
* **Windows.** At the last play of an arm with extra plays, the window of its extra plays except
  the last one has index at least $\mu^+$, which bounds the sum over this window by
  $2\sqrt{2h\log n}$; the last play costs at most $1$. The Cauchy–Schwarz inequality over the arms
  finishes.

## References

* N. Levine, K. Crammer and S. Mannor, *Rotting Bandits*, NIPS 2017 (not read; unverified), for the
  model of arms that wear out.
* J. Seznec, P. Ménard, A. Lazaric and M. Valko, *A Single Algorithm for Both Restless and Rested
  Rotting Bandits*, AISTATS 2020 (not read; unverified), for optimism over windows of the last
  observations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {Ω : Type*} {K : ℕ}

/-! ### The run -/

/-- **Number of earlier plays of an arm in a run.** For a run that plays an arm $A_u(\omega)$ among
the arms $0, \dots, K - 1$ in every round $u = 0, 1, \dots$, the number of plays of the arm $i$
before the round $t$ is the number of rounds $u < t$ with $A_u(\omega) = i$.

Source: introduced here. -/
def runPullCount (A : ℕ → Ω → Fin K) (t : ℕ) (i : Fin K) (ω : Ω) : ℕ :=
  #{u ∈ range t | A u ω = i}

/-- **Smallest upper confidence bound over windows of the last observations.** Let $K$ arms have
real observations $X_{i,j}(\omega)$, $j = 0, 1, \dots$, and let $n \in \mathbb{N}$. The index of the
arm $i$ after $N$ observations is $1$ if $N = 0$ and otherwise $$\min_{1 \le h \le N} \Bigl(\frac1h
\sum_{j = N - h}^{N - 1} X_{i,j} + \sqrt{\frac{2 \log n}{h}}\Bigr),$$ with $\log 0 = 0$.

Source: an index of this kind, the smallest upper confidence bound over the windows of the last
observations of an arm, is that of J. Seznec, P. Ménard, A. Lazaric and M. Valko, *A Single
Algorithm for Both Restless and Rested Rotting Bandits*, AISTATS 2020 (not read; unverified); here
with the width $\sqrt{2 \log n / h}$ and the value $1$ before the first play. -/
noncomputable def rottingIndex (n : ℕ) (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) (N : ℕ) (ω : Ω) :
    ℝ :=
  if hN : N = 0 then 1 else
    (Icc 1 N).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hN⟩⟩ fun h ↦
      (h : ℝ)⁻¹ * ∑ j ∈ range h, X i (N - h + j) ω + √(2 * Real.log n / h)

-- One more round adds one to the count of the arm played in it.
private theorem runPullCount_succ (A : ℕ → Ω → Fin K) (t : ℕ) (i : Fin K) (ω : Ω) :
    runPullCount A (t + 1) i ω = runPullCount A t i ω + if A t ω = i then 1 else 0 := by
  simp only [runPullCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

-- The counts do not decrease.
private theorem runPullCount_mono (A : ℕ → Ω → Fin K) (i : Fin K) (ω : Ω) {t u : ℕ}
    (htu : t ≤ u) : runPullCount A t i ω ≤ runPullCount A u i ω :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 htu))

-- The count before the round `t` is at most `t`.
private theorem runPullCount_le (A : ℕ → Ω → Fin K) (t : ℕ) (i : Fin K) (ω : Ω) :
    runPullCount A t i ω ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)

-- The counts add up to the number of rounds.
private theorem sum_runPullCount (A : ℕ → Ω → Fin K) (n : ℕ) (ω : Ω) :
    ∑ i, runPullCount A n i ω = n := by
  induction n with
  | zero => simp [runPullCount]
  | succ n ih =>
    simp only [runPullCount_succ, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

-- Summing over the rounds a function of the arm played and of its count gives, for each arm,
-- the sum of the function over the counts `0, 1, …, N_i(n) - 1`.
private theorem sum_rounds (A : ℕ → Ω → Fin K) (f : Fin K → ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ∑ t ∈ range n, f (A t ω) (runPullCount A t (A t ω) ω) =
      ∑ i, ∑ s ∈ range (runPullCount A n i ω), f i s := by
  induction n with
  | zero => simp [runPullCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [runPullCount_succ]
    have e : ∀ i, ∑ s ∈ range (runPullCount A n i ω + if A n ω = i then 1 else 0), f i s =
        ∑ s ∈ range (runPullCount A n i ω), f i s +
          if A n ω = i then f i (runPullCount A n i ω) else 0 := by
      intro i
      split_ifs
      · rw [Finset.sum_range_succ]
      · simp
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

-- For every count `k < N_i(n)` there is a round before `n` in which the arm `i` is played after
-- `k` plays.
private theorem exists_round (A : ℕ → Ω → Fin K) (i : Fin K) (ω : Ω) {n k : ℕ}
    (hk : k < runPullCount A n i ω) : ∃ t < n, A t ω = i ∧ runPullCount A t i ω = k := by
  induction n with
  | zero => simp [runPullCount] at hk
  | succ n ih =>
    rw [runPullCount_succ] at hk
    by_cases hlt : k < runPullCount A n i ω
    · obtain ⟨t, ht, h1, h2⟩ := ih hlt
      exact ⟨t, by omega, h1, h2⟩
    · split_ifs at hk with h
      · exact ⟨n, by omega, h, by omega⟩
      · omega

/-! ### The index -/

-- The good event at the outcome `ω`: every average of a window of `1 ≤ h ≤ n` consecutive
-- observations of an arm, starting before `n`, is within `√(2 log n / h)` of the average of their
-- means.
private def Good (n : ℕ) (X : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℕ → ℝ) (ω : Ω) : Prop :=
  ∀ i, ∀ a < n, ∀ h ∈ Icc 1 n, |(h : ℝ)⁻¹ * ∑ j ∈ range h, X i (a + j) ω -
    (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j)| ≤ √(2 * Real.log n / h)

-- The index is at most the value of each window.
private theorem rottingIndex_le (n : ℕ) (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) {N h : ℕ}
    (hh : h ∈ Icc 1 N) (ω : Ω) :
    rottingIndex n X i N ω ≤
      (h : ℝ)⁻¹ * ∑ j ∈ range h, X i (N - h + j) ω + √(2 * Real.log n / h) := by
  have hN : N ≠ 0 := by have := (Finset.mem_Icc.1 hh); omega
  simp only [rottingIndex, hN, ↓reduceDIte]
  exact Finset.inf'_le (fun h' : ℕ ↦ (h' : ℝ)⁻¹ * ∑ j ∈ range h', X i (N - h' + j) ω +
    √(2 * Real.log n / h')) hh

-- On the good event, the index of an arm after `N < n` observations is at least the mean of its
-- next observation.
private theorem le_rottingIndex {n : ℕ} {X : Fin K → ℕ → Ω → ℝ} {μ : Fin K → ℕ → ℝ} {ω : Ω}
    (hG : Good n X μ ω) (hμ1 : ∀ i s, μ i s ≤ 1) (hanti : ∀ i, Antitone (μ i)) (i : Fin K)
    {N : ℕ} (hN : N < n) : μ i N ≤ rottingIndex n X i N ω := by
  by_cases h0 : N = 0
  · simp only [rottingIndex, h0, ↓reduceDIte]
    exact hμ1 i 0
  simp only [rottingIndex, h0, ↓reduceDIte]
  refine Finset.le_inf' _ _ fun h hh ↦ ?_
  obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.1 hh
  have hG' := abs_le.1 (hG i (N - h) (by omega) h (Finset.mem_Icc.2 ⟨hh1, by omega⟩))
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hwin : μ i N ≤ (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (N - h + j) := by
    rw [le_inv_mul_iff₀ hh0]
    calc (h : ℝ) * μ i N = ∑ _j ∈ range h, μ i N := by simp
      _ ≤ ∑ j ∈ range h, μ i (N - h + j) := Finset.sum_le_sum fun j hj ↦
          hanti i (by have := Finset.mem_range.1 hj; omega)
  have hsq : 0 ≤ √(2 * Real.log n / h) := Real.sqrt_nonneg _
  linarith [hG'.1]

/-! ### One outcome -/

-- A comparison of two allocations of the same number of plays: the loss of `b` against `a` is at
-- most the sum, over the plays of `b` beyond `a`, of `c` minus their value, when every value that
-- `b` does not take is at most `c`.
private theorem sum_sub_sum_le {f : Fin K → ℕ → ℝ} {a b : Fin K → ℕ} (hab : ∑ i, a i = ∑ i, b i)
    {c : ℝ} (hc : ∀ i, ∀ s, b i ≤ s → f i s ≤ c) :
    ∑ i, ∑ s ∈ range (a i), f i s - ∑ i, ∑ s ∈ range (b i), f i s ≤
      ∑ i, ∑ s ∈ Ico (a i) (b i), (c - f i s) := by
  have hper : ∀ i, ∑ s ∈ range (a i), f i s - ∑ s ∈ range (b i), f i s ≤
      (a i - b i : ℕ) * c - ∑ s ∈ Ico (a i) (b i), f i s := by
    intro i
    rcases le_total (a i) (b i) with h | h
    · rw [← Finset.sum_range_add_sum_Ico _ h, Nat.sub_eq_zero_of_le h]
      simp
    · rw [← Finset.sum_range_add_sum_Ico _ h, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have : ∑ s ∈ Ico (b i) (a i), f i s ≤ ∑ _s ∈ Ico (b i) (a i), c :=
        Finset.sum_le_sum fun s hs ↦ hc i s (Finset.mem_Ico.1 hs).1
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at this
      linarith
  have hnat : ∑ i, (a i - b i : ℕ) = ∑ i, (b i - a i : ℕ) := by
    have h1 : ∀ i, (a i - b i) + b i = (b i - a i) + a i := fun i ↦ by omega
    have h2 := congrArg (fun g : Fin K → ℕ ↦ ∑ i, g i) (funext h1)
    simp only [Finset.sum_add_distrib] at h2
    omega
  calc ∑ i, ∑ s ∈ range (a i), f i s - ∑ i, ∑ s ∈ range (b i), f i s
      = ∑ i, (∑ s ∈ range (a i), f i s - ∑ s ∈ range (b i), f i s) := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i, ((a i - b i : ℕ) * c - ∑ s ∈ Ico (a i) (b i), f i s) :=
        Finset.sum_le_sum fun i _ ↦ hper i
    _ = ∑ i, ((b i - a i : ℕ) * c - ∑ s ∈ Ico (a i) (b i), f i s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast hnat
    _ = ∑ i, ∑ s ∈ Ico (a i) (b i), (c - f i s) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

-- `Σ_i √a_i ≤ √(K Σ_i a_i)` for nonnegative `a_i`.
private theorem sum_sqrt_le {a : Fin K → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, √(a i) ≤ √(K * ∑ i, a i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun i ↦ √(a i))
  simp only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (ha _)] at h
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (a i))]
  exact Real.sqrt_le_sqrt h

-- On every outcome the regret is at most `n`, and on the good event it is at most
-- `K + 2 √(2 K n log n)`.
private theorem regret_le_of_good {n : ℕ} (hn : 1 ≤ n) (X : Fin K → ℕ → Ω → ℝ)
    {μ : Fin K → ℕ → ℝ} (hμ : ∀ i s, 0 ≤ μ i s ∧ μ i s ≤ 1) (hanti : ∀ i, Antitone (μ i))
    (A : ℕ → Ω → Fin K)
    (hmax : ∀ t < n, ∀ ω, ∀ j, rottingIndex n X j (runPullCount A t j ω) ω ≤
      rottingIndex n X (A t ω) (runPullCount A t (A t ω) ω) ω)
    {m : Fin K → ℕ} (hm : ∑ i, m i = n) (ω : Ω) :
    ∑ i, ∑ s ∈ range (m i), μ i s - ∑ i, ∑ s ∈ range (runPullCount A n i ω), μ i s ≤ n ∧
    (Good n X μ ω → ∑ i, ∑ s ∈ range (m i), μ i s -
      ∑ i, ∑ s ∈ range (runPullCount A n i ω), μ i s ≤ K + 2 * √(2 * K * n * Real.log n)) := by
  set Nn : Fin K → ℕ := fun i ↦ runPullCount A n i ω with hNn
  have hNsum : ∑ i, Nn i = n := sum_runPullCount A n ω
  constructor
  · have h1 : ∑ i, ∑ s ∈ range (m i), μ i s ≤ n := by
      calc ∑ i, ∑ s ∈ range (m i), μ i s ≤ ∑ i, ∑ _s ∈ range (m i), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ (hμ i s).2
        _ = n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            exact_mod_cast hm
    have h2 : 0 ≤ ∑ i, ∑ s ∈ range (Nn i), μ i s :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ (hμ i s).1
    linarith
  intro hG
  have hL : 0 ≤ 2 * Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg this
    linarith
  -- the best final value
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨A 0 ω, Finset.mem_univ _⟩
  obtain ⟨is, -, his⟩ := Finset.exists_max_image univ (fun i ↦ μ i (Nn i)) hne
  set c := μ is (Nn is) with hc
  have hc1 : c ≤ 1 := (hμ is _).2
  -- the played arm has index at least `c`
  have hplay : ∀ t < n, c ≤ rottingIndex n X (A t ω) (runPullCount A t (A t ω) ω) ω := by
    intro t ht
    have h1 : c ≤ μ is (runPullCount A t is ω) :=
      hanti is (runPullCount_mono A is ω ht.le)
    have h2 := le_rottingIndex hG (fun i s ↦ (hμ i s).2) hanti is
      (N := runPullCount A t is ω) (lt_of_le_of_lt (runPullCount_le A t is ω) ht)
    exact (h1.trans h2).trans (hmax t ht ω is)
  -- the comparison
  have hcmp := sum_sub_sum_le (f := μ) (a := m) (b := Nn) (by rw [hm, hNsum]) (c := c)
    fun i s hs ↦ (hanti i hs).trans (his i (Finset.mem_univ i))
  -- one arm
  have harm : ∀ i, ∑ s ∈ Ico (m i) (Nn i), (c - μ i s) ≤ 1 + 2 * √(2 * Real.log n) *
      √(Nn i : ℝ) := by
    intro i
    have hNle : runPullCount A n i ω ≤ n := runPullCount_le A n i ω
    have hround : ∀ k < runPullCount A n i ω, ∃ t < n, A t ω = i ∧ runPullCount A t i ω = k :=
      fun k hk ↦ exists_round A i ω hk
    simp only [hNn]
    generalize runPullCount A n i ω = Ni at hNle hround ⊢
    have hpos : 0 ≤ 2 * √(2 * Real.log n) * √(Ni : ℝ) := by positivity
    by_cases hle : Ni ≤ m i
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
      linarith
    push Not at hle
    obtain ⟨N', rfl⟩ : ∃ N', Ni = N' + 1 := ⟨Ni - 1, by omega⟩
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hlast : c - μ i N' ≤ 1 := by linarith [(hμ i N').1]
    obtain ⟨h, hh⟩ : ∃ h, h = N' - m i := ⟨_, rfl⟩
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · have : Ico (m i) N' = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [this, Finset.sum_empty]
      linarith
    -- the round of the last play
    obtain ⟨t, ht, hAt, hNt⟩ := hround N' (by omega)
    have hct := hplay t ht
    rw [hAt, hNt] at hct
    have hidx := rottingIndex_le n X i (N := N') (h := h) (Finset.mem_Icc.2 ⟨h0, by omega⟩) ω
    have hstart : N' - h = m i := by omega
    rw [hstart] at hidx
    have hG' := abs_le.1 (hG i (m i) (by omega) h (Finset.mem_Icc.2 ⟨h0, by omega⟩))
    have hh0 : (0 : ℝ) < h := by exact_mod_cast h0
    have hwin : (h : ℝ) * c - ∑ j ∈ range h, μ i (m i + j) ≤
        2 * (h * √(2 * Real.log n / h)) := by
      have hc' : c ≤ (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (m i + j) + 2 * √(2 * Real.log n / h) := by
        linarith [hG'.2]
      have := mul_le_mul_of_nonneg_left hc' hh0.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hh0.ne', one_mul] at this
      linarith
    have hsqrt : (h : ℝ) * √(2 * Real.log n / h) = √(2 * Real.log n) * √(h : ℝ) := by
      rw [Real.sqrt_div' _ hh0.le]
      have : √(h : ℝ) ≠ 0 := (Real.sqrt_pos.2 hh0).ne'
      field_simp
      rw [Real.sq_sqrt hh0.le]
      ring
    have hhN : √(h : ℝ) ≤ √((N' + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by
      have : h ≤ N' + 1 := by omega
      exact_mod_cast this)
    have hsum : ∑ s ∈ Ico (m i) N', (c - μ i s) =
        (h : ℝ) * c - ∑ j ∈ range h, μ i (m i + j) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← hh]
    rw [hsum]
    have h2 : 0 ≤ 2 * √(2 * Real.log n) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hhN h2
    rw [hsqrt] at hwin
    linarith
  -- the sum over the arms
  calc ∑ i, ∑ s ∈ range (m i), μ i s - ∑ i, ∑ s ∈ range (Nn i), μ i s
      ≤ ∑ i, ∑ s ∈ Ico (m i) (Nn i), (c - μ i s) := hcmp
    _ ≤ ∑ i, (1 + 2 * √(2 * Real.log n) * √(Nn i : ℝ)) := Finset.sum_le_sum fun i _ ↦ harm i
    _ = K + 2 * √(2 * Real.log n) * ∑ i, √(Nn i : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ K + 2 * √(2 * Real.log n) * √(K * n) := by
        have h := sum_sqrt_le (K := K) (a := fun i ↦ (Nn i : ℝ)) fun i ↦ Nat.cast_nonneg _
        have hs : ∑ i, (Nn i : ℝ) = n := by exact_mod_cast hNsum
        rw [hs] at h
        have h3 : 0 ≤ 2 * √(2 * Real.log n) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h h3]
    _ = K + 2 * √(2 * K * n * Real.log n) := by
        rw [mul_assoc 2, ← Real.sqrt_mul hL]
        congr 3
        ring

/-! ### The theorem -/

/-- **With rewards in $[0, 1]$, independent along each arm, and means that do not increase with the
number of plays, optimism over windows of the last observations has regret at most $K +
2\sqrt{2Kn\log n} + 2K/n$.** There are $K$ arms and a horizon of $n$ rounds. The $s$-th play of the
arm $i$ ($s = 0, 1, 2, \dots$) gives a reward $X_{i,s}$ with values in $[0, 1]$ and mean $\mu_i(s)$,
nonincreasing in $s$, and the rewards of each arm are independent. At each round $t = 0, \dots, n -
1$ the learner plays an arm $A_t$ and receives its next reward. With $N_i(t)$ the number of rounds
before $t$ in which the arm $i$ is played, the index of the arm $i$ after $N$ observations is $1$ if
$N = 0$ and otherwise $$\min_{1 \le h \le N} \Big(\frac1h \sum_{j = N - h}^{N - 1} X_{i,j} +
\sqrt{\frac{2\log n}{h}}\Big),$$ and $A_t$ is an arm of largest index at $N = N_{A_t}(t)$; the arms
are chosen measurably, with any rule for ties. Then for every choice of numbers of plays $m_1,
\dots, m_K$ with sum $n$, in particular the best one for the true means, $$\sum_i \sum_{s < m_i}
\mu_i(s) - \mathbb{E}\sum_{t < n} \mu_{A_t}(N_{A_t}(t)) \le K + 2\sqrt{2Kn\log n} + \frac{2K}{n}.$$

Source: the rotting bandit, in which the mean reward of an arm does not increase with its number of
plays, is from N. Levine, K. Crammer and S. Mannor, *Rotting Bandits*, NIPS 2017 (not read;
unverified). Playing the arm of largest smallest upper confidence bound over the windows of its last
observations, with a regret of the order of $\sqrt{K n \log n}$ for such arms, is from J. Seznec, P.
Ménard, A. Lazaric and M. Valko, *A Single Algorithm for Both Restless and Rested Rotting Bandits*,
AISTATS 2020 (not read; unverified). Derived here: the bound with the constants $K + 2\sqrt{2Kn\log
n} + 2K/n$ against every allocation of the $n$ plays, with its proof. -/
theorem rotting_bandit_regret_le [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s)) (hind : ∀ i, iIndepFun (X i) P)
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (μ : Fin K → ℕ → ℝ)
    (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i s) (hanti : ∀ i, Antitone (μ i))
    (A : ℕ → Ω → Fin K) (hAm : ∀ t < n, ∀ i, MeasurableSet {ω | A t ω = i})
    (hmax : ∀ t < n, ∀ ω, ∀ j, rottingIndex n X j (runPullCount A t j ω) ω ≤
      rottingIndex n X (A t ω) (runPullCount A t (A t ω) ω) ω)
    (m : Fin K → ℕ) (hm : ∑ i, m i = n) :
    ∑ i, ∑ s ∈ range (m i), μ i s -
        ∫ ω, ∑ t ∈ range n, μ (A t ω) (runPullCount A t (A t ω) ω) ∂P ≤
      K + 2 * √(2 * K * n * Real.log n) + 2 * K / n := by
  classical
  -- the case of no round
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 : ∀ i, m i = 0 := fun i ↦ by
      have := Finset.single_le_sum (f := m) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hm0]
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp at hm
      omega
    · exact hK
  have : IsProbabilityMeasure P := (hind ⟨0, hK⟩).isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the means lie in `[0, 1]`
  have hint : ∀ i s, Integrable (X i s) P := fun i s ↦
    Integrable.of_bound (hXm i s).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hX01 i s ω).1, (hX01 i s ω).2])
  have hμ : ∀ i s, 0 ≤ μ i s ∧ μ i s ≤ 1 := by
    intro i s
    rw [← hmean i s]
    refine ⟨integral_nonneg fun ω ↦ (hX01 i s ω).1, ?_⟩
    calc ∫ ω, X i s ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono (hint i s) (integrable_const _) fun ω ↦ (hX01 i s ω).2
      _ = 1 := by simp
  -- the bad event
  set c : ℕ → ℝ := fun h ↦ √(2 * Real.log n / h) with hc
  set bad : Fin K → ℕ → ℕ → Set Ω := fun i a h ↦
    {ω | c h < |(h : ℝ)⁻¹ * ∑ j ∈ range h, X i (a + j) ω -
      (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j)|} with hbad
  set B : Set Ω := ⋃ i, ⋃ a ∈ range n, ⋃ h ∈ Icc 1 n, bad i a h with hB
  have hbadm : ∀ i a h, MeasurableSet (bad i a h) := fun i a h ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hXm i _)).sub_const _))
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biUnion _ fun a _ ↦
      Finset.measurableSet_biUnion _ fun h _ ↦ hbadm i a h
  have hbadP : ∀ i a, ∀ h ∈ Icc 1 n, P (bad i a h) ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 4) := by
    intro i a h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
    have hinj : Function.Injective (fun j : Fin h ↦ a + (j : ℕ)) := fun x y hxy ↦
      Fin.ext (by simpa using hxy)
    have hZ := (hind i).precomp hinj
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZ
      (fun j ↦ (hXm i _).aemeasurable) (a := 0) (b := 1)
      (fun j ↦ ae_of_all _ fun ω ↦ hX01 i _ ω) (t := c h) (Real.sqrt_nonneg _)
    have hmeanZ : (1 / h : ℝ) * ∑ j : Fin h, ∫ ω, X i (a + j) ω ∂P =
        (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j) := by
      simp only [hmean, one_div]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ μ i (a + j))]
    have hexp : 2 * Real.exp (-2 * h * c h ^ 2 / (1 - 0) ^ 2) = 2 / (n : ℝ) ^ 4 := by
      have hcs : c h ^ 2 = 2 * Real.log n / h := by
        rw [hc]
        exact Real.sq_sqrt (by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have := Real.log_nonneg this
          positivity)
      rw [hcs, show -2 * (h : ℝ) * (2 * Real.log n / h) / (1 - 0) ^ 2 =
        -((4 : ℕ) * Real.log n) by field_simp; push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hn0]
      ring
    rw [hmeanZ, hexp] at hH
    have hsub : bad i a h ⊆ {ω | c h ≤ |(1 / h : ℝ) * ∑ j : Fin h, X i (a + j) ω -
        (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j)|} := by
      intro ω hω
      simp only [hbad, Set.mem_ofPred_eq] at hω ⊢
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ X i (a + j) ω), one_div]
      exact hω.le
    calc P (bad i a h) ≤ P {ω | c h ≤ |(1 / h : ℝ) * ∑ j : Fin h, X i (a + j) ω -
          (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j)|} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | c h ≤ |(1 / h : ℝ) * ∑ j : Fin h, X i (a + j) ω -
          (h : ℝ)⁻¹ * ∑ j ∈ range h, μ i (a + j)|}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 4) := ENNReal.ofReal_le_ofReal hH
  have hPB : P.real B ≤ 2 * K / (n : ℝ) ^ 2 := by
    have h1 : P B ≤ ∑ i, ∑ a ∈ range n, ∑ h ∈ Icc 1 n, P (bad i a h) :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ ↦
          measure_biUnion_finset_le _ _))
    have h2 : ∑ i, ∑ a ∈ range n, ∑ h ∈ Icc 1 n, P (bad i a h) ≤
        ∑ _i : Fin K, ∑ _a ∈ range n, ∑ _h ∈ Icc 1 n, ENNReal.ofReal (2 / (n : ℝ) ^ 4) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun h hh ↦
        hbadP i a h hh
    have h3 : ∑ _i : Fin K, ∑ _a ∈ range n, ∑ _h ∈ Icc 1 n, ENNReal.ofReal (2 / (n : ℝ) ^ 4) =
        ENNReal.ofReal (K * (n * (n * (2 / (n : ℝ) ^ 4)))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
        Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h4 : (K : ℝ) * (n * (n * (2 / (n : ℝ) ^ 4))) = 2 * K / (n : ℝ) ^ 2 := by
      field_simp
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ((h1.trans h2).trans_eq h3)).trans
      h4.le
  -- the regret on each outcome
  set C := (K : ℝ) + 2 * √(2 * K * n * Real.log n) with hC
  have hC0 : 0 ≤ C := by positivity
  set R0 := ∑ i, ∑ s ∈ range (m i), μ i s with hR0
  set W : Ω → ℝ := fun ω ↦ ∑ t ∈ range n, μ (A t ω) (runPullCount A t (A t ω) ω) with hW
  have hWeq : ∀ ω, W ω = ∑ i, ∑ s ∈ range (runPullCount A n i ω), μ i s := fun ω ↦
    sum_rounds A μ n ω
  have hpt : ∀ ω, R0 - W ω ≤ C + B.indicator (fun _ ↦ (n : ℝ)) ω := by
    intro ω
    obtain ⟨hle, hgood⟩ := regret_le_of_good hn X hμ hanti A hmax hm ω
    rw [hWeq]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      refine hgood fun i a ha h hh ↦ ?_
      by_contra hcon
      push Not at hcon
      exact hω (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨a, Finset.mem_range.2 ha,
        Set.mem_iUnion₂.2 ⟨h, hh, hcon⟩⟩⟩)
  -- measurability and integrability of the reward
  have hNm : ∀ i, Measurable fun ω ↦ runPullCount A n i ω := by
    intro i
    have e : (fun ω ↦ runPullCount A n i ω) =
        fun ω ↦ ∑ u ∈ range n, if A u ω = i then 1 else 0 := by
      funext ω
      simp only [runPullCount, Finset.card_filter]
    rw [e]
    exact Finset.measurable_sum _ fun u hu ↦ Measurable.ite (hAm u (Finset.mem_range.1 hu) i)
      measurable_const measurable_const
  have hWm : Measurable W := by
    have e : W = fun ω ↦ ∑ i, (fun N : ℕ ↦ ∑ s ∈ range N, μ i s) (runPullCount A n i ω) :=
      funext hWeq
    rw [e]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_of_countable (fun N : ℕ ↦ ∑ s ∈ range N, μ i s)).comp (hNm i)
  have hWint : Integrable W P := by
    refine Integrable.of_bound hWm.aestronglyMeasurable n (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, hWeq]
    have h0 : 0 ≤ ∑ i, ∑ s ∈ range (runPullCount A n i ω), μ i s :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ (hμ i s).1
    rw [abs_of_nonneg h0]
    calc ∑ i, ∑ s ∈ range (runPullCount A n i ω), μ i s ≤
          ∑ i, ∑ _s ∈ range (runPullCount A n i ω), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ (hμ i s).2
      _ = n := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact_mod_cast sum_runPullCount A n ω
  have hR : R0 - ∫ ω, W ω ∂P = ∫ ω, (R0 - W ω) ∂P := by
    rw [integral_sub (integrable_const _) hWint, integral_const]
    simp
  rw [hR]
  calc ∫ ω, (R0 - W ω) ∂P ≤ ∫ ω, (C + B.indicator (fun _ ↦ (n : ℝ)) ω) ∂P :=
        integral_mono ((integrable_const _).sub hWint)
          ((integrable_const _).add ((integrable_const _).indicator hBm)) hpt
    _ = C + P.real B * n := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm),
          integral_const, integral_indicator_const _ hBm]
        simp
    _ ≤ C + 2 * K / (n : ℝ) ^ 2 * n := by gcongr
    _ = C + 2 * K / n := by
        field_simp

end Cslib.MachineLearning.Bandit
