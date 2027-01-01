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
import CSLibExt.MachineLearning.OnlineGradientDescentAnytime

/-!
# Optimism in combinatorial semi-bandits

At each round a learner plays a set of base arms from a family of allowed sets, such as the edges of
a path or a list of items, and observes the reward of each base arm of the set. The optimistic
learner plays a set that maximizes the sum of upper confidence bounds on the means of its base arms;
its expected regret over $n \ge 1$ rounds is at most $K + 4\sqrt{2mKn\log n} + 2mK/n^2$ for $K$ base
arms and a nonempty family of sets of at most $m$ base arms, when the observations of each base arm
are independent with values in $[0, 1]$. The sum-of-upper-confidence-bounds selection principle is
used by CombUCB1 of Kveton, Wen, Ashkan and Szepesvári and CUCB of Chen, Wang and Yuan; the
confidence radii and initial indices here are specified below.

The family may have exponentially many sets: the bound does not depend on their number, the learner
needs no bound on it, and choosing a set is the maximization of a linear function over the family.
For fixed $K$ and $m$ the regret is at most of order $\sqrt{mKn\log n}$ as $n$ grows; no lower
bound is stated.

## Main statements

* `semiBandit_regret_le`: the bound on the regret.

## Proof

* **Good event.** By Hoeffding's inequality, every average of $1 \le s < n$ observations of every
  base arm is within $\sqrt{2\log n/s}$ of its mean, except with probability at most $2K/n^3$; on
  the remaining outcomes the regret is at most $mn$.
* **One round.** On the good event the indices are upper bounds on the means, so the gap of a
  round is at most the sum, over the base arms of the played set, of the index minus the mean,
  which is at most $1$ for an arm never observed and $2\sqrt{2\log n/s}$ after $s$ observations.
* **Sum over the rounds.** Grouping the rounds by base arm, the counts of a base arm run through
  $0, 1, \dots, N_n(i) - 1$, so its contribution is at most $1 + 4\sqrt{2\log n}\sqrt{N_n(i)}$.
  Since $\sum_i N_n(i) \le mn$, the Cauchy–Schwarz inequality gives
  $K + 4\sqrt{2mKn\log n}$.

## References

* B. Kveton, Z. Wen, A. Ashkan and Cs. Szepesvári, *Tight Regret Bounds for Stochastic
  Combinatorial Semi-Bandits*, AISTATS 2015 (not read; unverified).
* W. Chen, Y. Wang and Y. Yuan, *Combinatorial Multi-Armed Bandit: General Framework and
  Applications*, ICML 2013 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {Ω : Type*} {K : ℕ}

/-! ### The run -/

/-- **Number of earlier rounds whose set contains a base arm.** Let a set $A_u$ of base arms, among
$K$ base arms, be played at every round $u \in \mathbb{N}$. For a round $t$ and a base arm $i$,
$N_t(i)$ is the number of rounds $u < t$ with $i \in A_u$.

Source: introduced here as notation. -/
def setPullCount (A : ℕ → Ω → Finset (Fin K)) (t : ℕ) (i : Fin K) (ω : Ω) : ℕ :=
  #{u ∈ range t | i ∈ A u ω}

/-- **Optimistic index of a base arm in a semi-bandit.** Let $n$ be a natural number, the horizon,
and $X_{i, j}$ the real observation number $j = 0, 1, \dots$ of the base arm $i$. The index of $i$
after $s$ observations is $1$ if $s = 0$ and $$\frac{1}{s} \sum_{j < s} X_{i, j} + \sqrt{\frac{2
\log n}{s}}$$ otherwise, with $\log 0 = 0$.

Source: the upper confidence bounds of the optimistic rule of B. Kveton, Z. Wen, A. Ashkan and Cs.
Szepesvári, *Tight Regret Bounds for Stochastic Combinatorial Semi-Bandits*, AISTATS 2015 (not read;
unverified); here with the radius $\sqrt{2 \log n / s}$ and the index $1$ before the first
observation. -/
noncomputable def semiBanditIndex (n : ℕ) (X : Fin K → ℕ → Ω → ℝ) (i : Fin K) (s : ℕ) (ω : Ω) :
    ℝ :=
  if s = 0 then 1 else (s : ℝ)⁻¹ * ∑ j ∈ range s, X i j ω + √(2 * Real.log n / s)

-- One more round adds one to the count of the base arms of its set.
private theorem setPullCount_succ (A : ℕ → Ω → Finset (Fin K)) (t : ℕ) (i : Fin K) (ω : Ω) :
    setPullCount A (t + 1) i ω = setPullCount A t i ω + if i ∈ A t ω then 1 else 0 := by
  simp only [setPullCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

-- Summing over the rounds whose set contains `i` a function of the count of `i` before the round
-- gives the sum of the function over the counts `0, 1, …, N_n(i) - 1`.
private theorem sum_ite_setPullCount (A : ℕ → Ω → Finset (Fin K)) (i : Fin K) (ω : Ω)
    (b : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (if i ∈ A t ω then b (setPullCount A t i ω) else 0) =
      ∑ s ∈ range (setPullCount A n i ω), b s := by
  induction n with
  | zero => simp [setPullCount]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, setPullCount_succ]
    split_ifs
    · rw [Finset.sum_range_succ]
    · simp

-- The counts add up to the sizes of the sets.
private theorem sum_setPullCount (A : ℕ → Ω → Finset (Fin K)) (n : ℕ) (ω : Ω) :
    ∑ i, setPullCount A n i ω = ∑ t ∈ range n, #(A t ω) := by
  induction n with
  | zero => simp [setPullCount]
  | succ n ih =>
    simp only [setPullCount_succ, Finset.sum_add_distrib, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_boole]
    simp

/-! ### Sums of square roots -/

-- The width of the confidence interval after `s` observations: `1` for `s = 0` and
-- `2 √(2 log n / s)` otherwise.
private noncomputable def width (n s : ℕ) : ℝ :=
  if s = 0 then 1 else 2 * √(2 * Real.log n / s)

-- `Σ_{s<N} width(s) ≤ 1 + 4 √(2 log n) √N`.
private theorem sum_width_le (n N : ℕ) :
    ∑ s ∈ range N, width n s ≤ 1 + 4 * √(2 * Real.log n) * √(N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero, mul_zero,
      add_zero]
    norm_num
  have hsplit : ∑ s ∈ range N, width n s =
      1 + ∑ s ∈ range (N - 1), 2 * √(2 * Real.log n) * (1 / √((s : ℝ) + 1)) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', add_comm, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [width, Nat.succ_ne_zero, ↓reduceIte]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
    ring
  rw [hsplit, ← Finset.mul_sum]
  have h1 := Cslib.MachineLearning.OnlineGradientDescentAnytime.ogd_inv_sqrt_sum_le (N - 1)
  have h2 : √((N - 1 : ℕ) : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    exact this)
  have h3 : 0 ≤ 2 * √(2 * Real.log n) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h3]

-- `Σ_i √a_i ≤ √(K Σ_i a_i)` for nonnegative `a_i`.
private theorem sum_sqrt_le {a : Fin K → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, √(a i) ≤ √(K * ∑ i, a i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun i ↦ √(a i))
  simp only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (ha _)] at h
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (a i))]
  exact Real.sqrt_le_sqrt h

/-! ### One outcome -/

-- On an outcome where every average of `1 ≤ s < n` observations of every base arm is within
-- `√(2 log n / s)` of its mean, with means in `[0, 1]`, the regret of the run is at most
-- `K + 4 √(2 m K n log n)`; on every outcome it is at most `m n`.
private theorem regret_le_of_good {n m : ℕ} (hn : 1 ≤ n) (𝒜 : Finset (Finset (Fin K)))
    (h𝒜 : 𝒜.Nonempty) (hm : ∀ B ∈ 𝒜, #B ≤ m) (X : Fin K → ℕ → Ω → ℝ) {μ : Fin K → ℝ}
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1) (A : ℕ → Ω → Finset (Fin K)) (hA : ∀ t < n, ∀ ω, A t ω ∈ 𝒜)
    (hmax : ∀ t < n, ∀ ω, ∀ B ∈ 𝒜, ∑ i ∈ B, semiBanditIndex n X i (setPullCount A t i ω) ω ≤
      ∑ i ∈ A t ω, semiBanditIndex n X i (setPullCount A t i ω) ω) (ω : Ω) :
    0 ≤ ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) - ∑ i ∈ A t ω, μ i) ∧
    ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) - ∑ i ∈ A t ω, μ i) ≤ m * n ∧
    ((∀ i, ∀ s ∈ Finset.Ico 1 n,
        |(s : ℝ)⁻¹ * ∑ j ∈ range s, X i j ω - μ i| ≤ √(2 * Real.log n / s)) →
      ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) - ∑ i ∈ A t ω, μ i) ≤
        K + 4 * √(2 * m * K * n * Real.log n)) := by
  classical
  set M := 𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) with hM
  obtain ⟨Bs, hBs, hMBs⟩ := Finset.exists_mem_eq_sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i)
  have hgap0 : ∀ t < n, 0 ≤ M - ∑ i ∈ A t ω, μ i := fun t ht ↦ by
    have := Finset.le_sup' (fun B ↦ ∑ i ∈ B, μ i) (hA t ht ω)
    linarith
  have hgapm : ∀ t < n, M - ∑ i ∈ A t ω, μ i ≤ m := fun t ht ↦ by
    have h1 : 0 ≤ ∑ i ∈ A t ω, μ i := Finset.sum_nonneg fun i _ ↦ (hμ i).1
    have h2 : M ≤ m := by
      rw [hM, hMBs]
      calc ∑ i ∈ Bs, μ i ≤ ∑ _i ∈ Bs, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hμ i).2
        _ = #Bs := by simp
        _ ≤ m := by exact_mod_cast hm Bs hBs
    linarith
  refine ⟨Finset.sum_nonneg fun t ht ↦ hgap0 t (Finset.mem_range.1 ht), ?_, fun hgood ↦ ?_⟩
  · calc ∑ t ∈ range n, (M - ∑ i ∈ A t ω, μ i) ≤ ∑ _t ∈ range n, (m : ℝ) :=
          Finset.sum_le_sum fun t ht ↦ hgapm t (Finset.mem_range.1 ht)
      _ = m * n := by simp; ring
  -- the index is optimistic and at most the mean plus the width
  have hL : 0 ≤ 2 * Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg this
    linarith
  have hidx : ∀ t < n, ∀ i, μ i ≤ semiBanditIndex n X i (setPullCount A t i ω) ω ∧
      semiBanditIndex n X i (setPullCount A t i ω) ω - μ i ≤ width n (setPullCount A t i ω) := by
    intro t ht i
    set s := setPullCount A t i ω with hs
    have hst : s < n := by
      have : s ≤ t := by
        rw [hs, setPullCount]
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · simp only [semiBanditIndex, width, h0, ↓reduceIte]
      constructor <;> linarith [(hμ i).1, (hμ i).2]
    · have hs0 : s ≠ 0 := h0.ne'
      have hg := abs_le.1 (hgood i s (Finset.mem_Ico.2 ⟨h0, hst⟩))
      simp only [semiBanditIndex, width, hs0, ↓reduceIte]
      constructor <;> linarith [hg.1, hg.2]
  -- the gap of one round
  have hround : ∀ t < n, M - ∑ i ∈ A t ω, μ i ≤
      ∑ i, if i ∈ A t ω then width n (setPullCount A t i ω) else 0 := by
    intro t ht
    have h1 : M ≤ ∑ i ∈ Bs, semiBanditIndex n X i (setPullCount A t i ω) ω := by
      rw [hM, hMBs]
      exact Finset.sum_le_sum fun i _ ↦ (hidx t ht i).1
    have h2 := hmax t ht ω Bs hBs
    have h3 : ∑ i ∈ A t ω, semiBanditIndex n X i (setPullCount A t i ω) ω - ∑ i ∈ A t ω, μ i ≤
        ∑ i ∈ A t ω, width n (setPullCount A t i ω) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ (hidx t ht i).2
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  -- the sum over the rounds
  have hN : ∑ i, (setPullCount A n i ω : ℝ) ≤ m * n := by
    have := sum_setPullCount A n ω
    have h2 : ∑ t ∈ range n, #(A t ω) ≤ ∑ _t ∈ range n, m :=
      Finset.sum_le_sum fun t ht ↦ hm _ (hA t (Finset.mem_range.1 ht) ω)
    have h3 : ∑ i, setPullCount A n i ω ≤ m * n := by
      rw [this]
      simpa [mul_comm] using h2
    exact_mod_cast h3
  calc ∑ t ∈ range n, (M - ∑ i ∈ A t ω, μ i)
      ≤ ∑ t ∈ range n, ∑ i, (if i ∈ A t ω then width n (setPullCount A t i ω) else 0) :=
        Finset.sum_le_sum fun t ht ↦ hround t (Finset.mem_range.1 ht)
    _ = ∑ i, ∑ s ∈ range (setPullCount A n i ω), width n s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ sum_ite_setPullCount A i ω (width n) n
    _ ≤ ∑ i, (1 + 4 * √(2 * Real.log n) * √(setPullCount A n i ω : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ sum_width_le n _
    _ = K + 4 * √(2 * Real.log n) * ∑ i, √(setPullCount A n i ω : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ K + 4 * √(2 * Real.log n) * √(K * (m * n)) := by
        have h := sum_sqrt_le (K := K) (a := fun i ↦ (setPullCount A n i ω : ℝ))
          fun i ↦ Nat.cast_nonneg _
        have h2 : √(K * ∑ i, (setPullCount A n i ω : ℝ)) ≤ √(K * (m * n)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
        have h3 : 0 ≤ 4 * √(2 * Real.log n) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (h.trans h2) h3]
    _ = K + 4 * √(2 * m * K * n * Real.log n) := by
        rw [mul_assoc 4, ← Real.sqrt_mul hL]
        congr 3
        ring

/-! ### The theorem -/

/-- **Optimism in combinatorial semi-bandits has regret at most
$K + 4\sqrt{2mKn\log n} + 2mK/n^2$.** There are $K$ base arms and a nonempty finite family
$\mathcal A$ of allowed sets of base arms, each with at most $m$ elements. The $s$-th observation of
the base arm $i$ ($s = 0, 1, 2, \dots$) is a random variable $X_{i,s}$ with values in $[0, 1]$ and
mean $\mu_i$, and the observations of each base arm are independent. The horizon is $n \ge 1$.

At each round $t = 0, \dots, n - 1$ the learner plays a set $A_t \in \mathcal A$ and observes the
next observation of each base arm of $A_t$. With $N_t(i)$ the number of rounds before $t$ whose set
contains $i$, the index of the base arm $i$ is $U_i = 1$ if $N_t(i) = 0$ and
$$U_i = \frac{1}{N_t(i)} \sum_{s < N_t(i)} X_{i,s} + \sqrt{\frac{2 \log n}{N_t(i)}}$$
otherwise, and $A_t$ maximizes $\sum_{i \in A} U_i$ over $A \in \mathcal A$; the sets are chosen
measurably, with any rule for ties. Then the regret against the best set for the true means
satisfies
$$\mathbb{E}\sum_{t < n} \Big(\max_{A \in \mathcal A} \sum_{i \in A} \mu_i
{} - \sum_{i \in A_t} \mu_i\Big) \le K + 4\sqrt{2mKn\log n} + \frac{2mK}{n^2}.$$

Source: the sum-of-upper-confidence-bounds selection principle is used by CombUCB1 of B. Kveton, Z.
Wen, A. Ashkan and Cs. Szepesvári, *Tight Regret Bounds for Stochastic Combinatorial Semi-Bandits*,
AISTATS 2015 (not read; unverified), who prove a regret bound of the order of $\sqrt{m K n \log n}$
that does not depend on the gaps; that principle is also used by the CUCB algorithm of W. Chen, Y.
Wang and Y. Yuan, *Combinatorial Multi-Armed Bandit: General Framework and Applications*, ICML 2013
(not read; unverified), whose bounds depend on the gaps. Derived here: this bound with its
constants, with its proof. -/
theorem semiBandit_regret_le [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (hn1 : 1 ≤ n) (𝒜 : Finset (Finset (Fin K))) (h𝒜 : 𝒜.Nonempty)
    (hm : ∀ B ∈ 𝒜, #B ≤ m) (X : Fin K → ℕ → Ω → ℝ) (hXm : ∀ i s, Measurable (X i s))
    (hind : ∀ i, iIndepFun (X i) P) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : Fin K → ℝ) (hmean : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (A : ℕ → Ω → Finset (Fin K))
    (hA : ∀ t < n, ∀ ω, A t ω ∈ 𝒜) (hAm : ∀ t < n, ∀ i, MeasurableSet {ω | i ∈ A t ω})
    (hmax : ∀ t < n, ∀ ω, ∀ B ∈ 𝒜, ∑ i ∈ B, semiBanditIndex n X i (setPullCount A t i ω) ω ≤
      ∑ i ∈ A t ω, semiBanditIndex n X i (setPullCount A t i ω) ω) :
    ∫ ω, ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) - ∑ i ∈ A t ω, μ i) ∂P ≤
      K + 4 * √(2 * m * K * n * Real.log n) + 2 * m * K / (n : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : ∀ B : Finset (Fin 0), ∑ i ∈ B, μ i = 0 := fun B ↦
      Finset.sum_eq_zero fun i _ ↦ i.elim0
    simp [h0]
  have : IsProbabilityMeasure P := (hind ⟨0, hK⟩).isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the means lie in `[0, 1]`
  have hint : ∀ i s, Integrable (X i s) P := fun i s ↦
    Integrable.of_bound (hXm i s).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hX01 i s ω).1, (hX01 i s ω).2])
  have hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := by
    intro i
    rw [← hmean i 0]
    refine ⟨integral_nonneg fun ω ↦ (hX01 i 0 ω).1, ?_⟩
    calc ∫ ω, X i 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono (hint i 0) (integrable_const _) fun ω ↦ (hX01 i 0 ω).2
      _ = 1 := by simp
  -- the bad event
  set c : ℕ → ℝ := fun s ↦ √(2 * Real.log n / s) with hc
  set bad : Fin K → ℕ → Set Ω := fun i s ↦
    {ω | c s < |(s : ℝ)⁻¹ * ∑ j ∈ range s, X i j ω - μ i|} with hbad
  set B : Set Ω := ⋃ i, ⋃ s ∈ Finset.Ico 1 n, bad i s with hB
  have hbadm : ∀ i s, MeasurableSet (bad i s) := fun i s ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hXm i j)).sub_const _))
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun i ↦ Finset.measurableSet_biUnion _ fun s _ ↦ hbadm i s
  have hbadP : ∀ i, ∀ s ∈ Finset.Ico 1 n, P (bad i s) ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 4) := by
    intro i s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.1 hs).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hinj : Function.Injective (fun j : Fin s ↦ (j : ℕ)) := fun a b h ↦ Fin.ext h
    have hZ := (hind i).precomp hinj
    have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZ
      (fun j ↦ (hXm i j).aemeasurable) (a := 0) (b := 1)
      (fun j ↦ ae_of_all _ fun ω ↦ hX01 i j ω) (t := c s) (Real.sqrt_nonneg _)
    have hmeanZ : (1 / s : ℝ) * ∑ j : Fin s, ∫ ω, X i j ω ∂P = μ i := by
      simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hexp : 2 * Real.exp (-2 * s * c s ^ 2 / (1 - 0) ^ 2) = 2 / (n : ℝ) ^ 4 := by
      have hcs : c s ^ 2 = 2 * Real.log n / s := by
        rw [hc]
        exact Real.sq_sqrt (by positivity)
      rw [hcs, show -2 * (s : ℝ) * (2 * Real.log n / s) / (1 - 0) ^ 2 =
        -((4 : ℕ) * Real.log n) by field_simp; push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hn0]
      ring
    rw [hmeanZ, hexp] at hH
    have hsub : bad i s ⊆ {ω | c s ≤ |(1 / s : ℝ) * ∑ j : Fin s, X i j ω - μ i|} := by
      intro ω hω
      simp only [hbad, Set.mem_ofPred_eq] at hω ⊢
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ X i j ω), one_div]
      exact hω.le
    calc P (bad i s) ≤ P {ω | c s ≤ |(1 / s : ℝ) * ∑ j : Fin s, X i j ω - μ i|} :=
          measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | c s ≤ |(1 / s : ℝ) * ∑ j : Fin s, X i j ω - μ i|}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 / (n : ℝ) ^ 4) := ENNReal.ofReal_le_ofReal hH
  have hPB : P.real B ≤ 2 * K / (n : ℝ) ^ 3 := by
    have h1 : P B ≤ ∑ i, ∑ s ∈ Finset.Ico 1 n, P (bad i s) :=
      (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ measure_biUnion_finset_le _ _)
    have h2 : ∑ i, ∑ s ∈ Finset.Ico 1 n, P (bad i s) ≤
        ∑ _i : Fin K, ∑ _s ∈ Finset.Ico 1 n, ENNReal.ofReal (2 / (n : ℝ) ^ 4) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s hs ↦ hbadP i s hs
    have h3 : ∑ _i : Fin K, ∑ _s ∈ Finset.Ico 1 n, ENNReal.ofReal (2 / (n : ℝ) ^ 4) =
        ENNReal.ofReal (K * ((n - 1 : ℕ) * (2 / (n : ℝ) ^ 4))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ico,
        nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have h4 : (K : ℝ) * ((n - 1 : ℕ) * (2 / (n : ℝ) ^ 4)) ≤ 2 * K / (n : ℝ) ^ 3 := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have e : 2 * (K : ℝ) / n ^ 3 = K * (n * (2 / n ^ 4)) := by field_simp
      rw [e]
      gcongr
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ((h1.trans h2).trans_eq h3)).trans h4
  -- the bound on each outcome
  set C := (K : ℝ) + 4 * √(2 * m * K * n * Real.log n) with hC
  have hC0 : 0 ≤ C := by positivity
  set R : Ω → ℝ := fun ω ↦
    ∑ t ∈ range n, (𝒜.sup' h𝒜 (fun B ↦ ∑ i ∈ B, μ i) - ∑ i ∈ A t ω, μ i) with hR
  have hpt : ∀ ω, R ω ≤ C + B.indicator (fun _ ↦ (m * n : ℝ)) ω := by
    intro ω
    obtain ⟨-, hmn, hgood⟩ := regret_le_of_good hn1 𝒜 h𝒜 hm X hμ A hA hmax ω
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      refine hgood fun i s hs ↦ ?_
      by_contra h
      push Not at h
      exact hω (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨s, hs, h⟩⟩)
  -- integrability
  have hRm : Measurable R := by
    refine Finset.measurable_sum _ fun t ht ↦ measurable_const.sub ?_
    have e : (fun ω ↦ ∑ i ∈ A t ω, μ i) = fun ω ↦ ∑ i, if i ∈ A t ω then μ i else 0 := by
      funext ω
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hAm t (Finset.mem_range.1 ht) i)
      measurable_const measurable_const
  have hRint : Integrable R P := by
    refine Integrable.of_bound hRm.aestronglyMeasurable (m * n) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨h0, hmn, -⟩ := regret_le_of_good hn1 𝒜 h𝒜 hm X hμ A hA hmax ω
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hmn
  calc ∫ ω, R ω ∂P ≤ ∫ ω, (C + B.indicator (fun _ ↦ (m * n : ℝ)) ω) ∂P :=
        integral_mono hRint ((integrable_const _).add ((integrable_const _).indicator hBm)) hpt
    _ = C + P.real B * (m * n) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm),
          integral_const, integral_indicator_const _ hBm]
        simp
    _ ≤ C + 2 * K / (n : ℝ) ^ 3 * (m * n) := by gcongr
    _ = C + 2 * m * K / (n : ℝ) ^ 2 := by
        field_simp

end Cslib.MachineLearning.Bandit
