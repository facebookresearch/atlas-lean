/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.HoeffdingBounded

/-!
# UCB with corrupted rewards

In a stochastic bandit with corrupted rewards, the learner sees changed rewards instead of the true
ones. If the total change of the observed rewards of each arm is at most a known `C`, UCB with the
confidence intervals enlarged by `C / N` plays a suboptimal arm `i` at most
`8 log n / Δ_i² + 4C / Δ_i + 1` times in expectation (up to `2K / n²`), and its regret for the true
means is at most `∑_{Δ_i > 0} (8 log n / Δ_i + Δ_i)` plus `4C` for each suboptimal arm (up to
`2K / n²`).

The true rewards are given by a table: the `s`-th true reward of arm `i` is `X i s`, and the
`s`-th observed reward is `Y i s`, with `∑_{s < n} |Y i s - X i s| ≤ C` for every arm.

## Statement

* `corruptedUCB_regret_le`: the bounds on the expected pull counts and on the regret.

## References

* T. Lykouris, V. Mirrokni and R. Paes Leme, *Stochastic Bandits Robust to Adversarial
  Corruptions*, Proceedings of the 50th Annual ACM Symposium on Theory of Computing (STOC 2018)
  (not read; unverified).
* A. Gupta, T. Koren and K. Talwar, *Better Algorithms for Stochastic Bandits with Adversarial
  Corruptions*, Proceedings of the 32nd Conference on Learning Theory (COLT 2019) (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

/-! ### One run on the good event -/

section Pathwise

variable {K : ℕ}

-- The number of rounds before round `t` that play the arm `i`.
private def plays (a : ℕ → Fin K) (i : Fin K) (t : ℕ) : ℕ := #{u ∈ range t | a u = i}

-- The index of the arm `j` after `m` plays, computed from its first `m` observed rewards and
-- enlarged by `C / m`.
private noncomputable def cIndex (y : Fin K → ℕ → ℝ) (C : ℝ) (n : ℕ) (j : Fin K) (m : ℕ) : ℝ :=
  if m = 0 then 1 else (∑ s ∈ range m, y j s) / m + √(2 * Real.log n / m) + C / m

-- The last play of an arm: `N_i(n) = N_i(t) + 1` for the last round `t < n` that plays `i`.
private theorem exists_last_play (a : ℕ → Fin K) (i : Fin K) {n : ℕ} (h : 0 < plays a i n) :
    ∃ t < n, a t = i ∧ plays a i n = plays a i t + 1 := by
  set F := {u ∈ range n | a u = i} with hF
  have hne : F.Nonempty := Finset.card_pos.1 h
  set t := F.max' hne with ht
  have htF : t ∈ F := F.max'_mem hne
  rw [hF, Finset.mem_filter, Finset.mem_range] at htF
  refine ⟨t, htF.1, htF.2, ?_⟩
  have hset : F = insert t {u ∈ range t | a u = i} := by
    ext u
    simp only [hF, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hu, hau⟩
      have hle : u ≤ t := F.le_max' u (by simp [hF, hu, hau])
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hlt, hau⟩
      · exact Or.inl heq
    · rintro (rfl | ⟨hu, hau⟩)
      · exact htF
      · exact ⟨hu.trans htF.1, hau⟩
  unfold plays
  rw [← hF, hset, Finset.card_insert_of_notMem (by simp)]

-- If the true mean of the first `m ≤ n` rewards is within `b` of `μ`, the observed mean is within
-- `b + C / m`.
private theorem abs_obs_sub_le (x y : ℕ → ℝ) {n m : ℕ} (hm : m ≤ n) {C : ℝ}
    (hy : ∑ s ∈ range n, |y s - x s| ≤ C) {μ b : ℝ} (hx : |(∑ s ∈ range m, x s) / m - μ| ≤ b) :
    |(∑ s ∈ range m, y s) / m - μ| ≤ b + C / m := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsum : |∑ s ∈ range m, y s - ∑ s ∈ range m, x s| ≤ C := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hy)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hm)
      fun _ _ _ ↦ abs_nonneg _
  have hdiv : |(∑ s ∈ range m, y s) / m - (∑ s ∈ range m, x s) / m| ≤ C / m := by
    rw [← sub_div, abs_div, abs_of_nonneg hm0]
    exact div_le_div_of_nonneg_right hsum hm0
  calc |(∑ s ∈ range m, y s) / m - μ|
      = |((∑ s ∈ range m, y s) / m - (∑ s ∈ range m, x s) / m) +
          ((∑ s ∈ range m, x s) / m - μ)| := by ring_nf
    _ ≤ C / m + b := (abs_add_le _ _).trans (add_le_add hdiv hx)
    _ = b + C / m := add_comm _ _

-- On the good event of the true rewards, an arm of gap `Δ > 0` is played at most
-- `8 log n / Δ² + 4C / Δ + 1` times.
private theorem plays_le_of_good [NeZero K] (x y : Fin K → ℕ → ℝ) (μ : Fin K → ℝ)
    (hμ1 : ∀ i, μ i ≤ 1) (n : ℕ) {C : ℝ} (hy : ∀ i, ∑ s ∈ range n, |y i s - x i s| ≤ C)
    (a : ℕ → Fin K)
    (hplay : ∀ t < n, ∀ j, cIndex y C n j (plays a j t) ≤ cIndex y C n (a t) (plays a (a t) t))
    (hgood : ∀ i, ∀ s, 1 ≤ s → s < n →
      |(∑ k ∈ range s, x i k) / s - μ i| ≤ √(2 * Real.log n / s))
    {i : Fin K} (hi : μ i < univ.sup' univ_nonempty μ) :
    (plays a i n : ℝ) ≤ 8 * Real.log n / (univ.sup' univ_nonempty μ - μ i) ^ 2 +
      4 * C / (univ.sup' univ_nonempty μ - μ i) + 1 := by
  set μs := univ.sup' univ_nonempty μ with hμs
  set Δ := μs - μ i with hΔ
  have hΔ0 : 0 < Δ := sub_pos.2 hi
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hC : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hy i)
  have hB0 : 0 ≤ 8 * Real.log n / Δ ^ 2 + 4 * C / Δ := by positivity
  have hplays_le : ∀ j t, plays a j t ≤ t := fun j t ↦ by
    unfold plays; exact (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.eq_zero_or_pos (plays a i n) with h0 | hpos
  · rw [h0, Nat.cast_zero]; linarith
  obtain ⟨t, htn, hat, hlast⟩ := exists_last_play a i hpos
  rw [hlast]
  push_cast
  rcases Nat.eq_zero_or_pos (plays a i t) with hS0 | hS1
  · rw [hS0, Nat.cast_zero]; linarith
  set s := plays a i t with hs
  have hsn : s < n := lt_of_le_of_lt (hplays_le i t) htn
  have hsR : (0 : ℝ) < s := by exact_mod_cast hS1
  set b := √(2 * Real.log n / s) with hb
  -- The played arm has index at most `μ_i + 2b + 2C/s`.
  have hUi : cIndex y C n i s ≤ μ i + 2 * b + 2 * (C / s) := by
    unfold cIndex
    split_ifs with h0
    · omega
    have := abs_obs_sub_le (x i) (y i) hsn.le (hy i) (hgood i s hS1 hsn)
    rw [abs_le] at this
    linarith
  -- The best arm has index at least `μ*`.
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' univ_nonempty μ
  have hUc : μs ≤ cIndex y C n c (plays a c t) := by
    unfold cIndex
    split_ifs with hc0
    · rw [hμs, hc]; exact hμ1 c
    · have hc1 : 1 ≤ plays a c t := Nat.one_le_iff_ne_zero.2 hc0
      have hcn : plays a c t < n := lt_of_le_of_lt (hplays_le c t) htn
      have := abs_obs_sub_le (x c) (y c) hcn.le (hy c) (hgood c _ hc1 hcn)
      rw [abs_le] at this
      rw [hμs, hc]
      linarith
  have hmain := hplay t htn c
  rw [hat] at hmain
  have hΔb : Δ ≤ 2 * b + 2 * (C / s) := by linarith
  have hb2 : b ^ 2 * s = 2 * Real.log n := by
    rw [hb, Real.sq_sqrt (by positivity)]; field_simp
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  -- `Δ s ≤ 2 b s + 2C` and `2 b s Δ ≤ Δ² s / 2 + 4 log n`.
  have h1 : Δ * s ≤ 2 * b * s + 2 * C := by
    have := mul_le_mul_of_nonneg_right hΔb hsR.le
    have e : (2 * b + 2 * (C / s)) * s = 2 * b * s + 2 * C := by field_simp
    linarith
  have h2 : 2 * b * s * Δ ≤ Δ ^ 2 * s / 2 + 4 * Real.log n := by
    have hsq := sq_nonneg (Δ * s - 2 * (b * s))
    have : 0 ≤ (Δ * s - 2 * (b * s)) ^ 2 / (2 * s) := by positivity
    have e : (Δ * s - 2 * (b * s)) ^ 2 / (2 * s) =
        Δ ^ 2 * s / 2 - 2 * b * s * Δ + 2 * (b ^ 2 * s) := by field_simp; ring
    rw [e, hb2] at this
    linarith
  have h3 : Δ ^ 2 * s ≤ 8 * Real.log n + 4 * C * Δ := by nlinarith
  have hsle : (s : ℝ) ≤ 8 * Real.log n / Δ ^ 2 + 4 * C / Δ := by
    have e : 8 * Real.log n / Δ ^ 2 + 4 * C / Δ = (8 * Real.log n + 4 * C * Δ) / Δ ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  linarith

end Pathwise

/-! ### The good event -/

section Good

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
  {X : Fin K → ℕ → Ω → ℝ}

-- The mean of the first `s` rewards of an arm is measurable.
private theorem measurable_avg (hXm : ∀ i s, Measurable (X i s)) (i : Fin K) (s : ℕ) :
    Measurable fun ω ↦ (∑ k ∈ range s, X i k ω) / s :=
  (Finset.measurable_sum _ fun k _ ↦ hXm i k).div_const _

-- Hoeffding's inequality: the mean of the first `s` rewards of an arm is farther than
-- `√(2 log n / s)` from the mean of the arm with probability at most `2 / n⁴`.
private theorem measureReal_bad_le (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (i : Fin K) {s n : ℕ} (hs : 1 ≤ s)
    (hsn : s < n) :
    P.real {ω | √(2 * Real.log n / s) < |(∑ k ∈ range s, X i k ω) / s - μ i|} ≤
      2 / (n : ℝ) ^ 4 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set t := √(2 * Real.log n / s) with ht
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (μ := P) (Z := fun k : Fin s ↦ X i k) ((hind i).precomp Fin.val_injective)
    (fun k ↦ (hXm i k).aemeasurable) (a := 0) (b := 1)
    (fun k ↦ ae_of_all _ fun ω ↦ hX01 i k ω) (Real.sqrt_nonneg (2 * Real.log n / s))
  have hset : {ω | t < |(∑ k ∈ range s, X i k ω) / s - μ i|} ⊆
      {ω | t ≤ |(1 / s : ℝ) * ∑ k : Fin s, X i k ω - (1 / s : ℝ) * ∑ k : Fin s, P[X i k]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have e1 : (1 / s : ℝ) * ∑ k : Fin s, X i k ω = (∑ k ∈ range s, X i k ω) / s := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ X i k ω)]; ring
    have e2 : (1 / s : ℝ) * ∑ k : Fin s, P[X i k] = μ i := by
      simp only [hμ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e1, e2]
    exact hω.le
  refine (measureReal_mono hset (measure_ne_top _ _)).trans (h.trans (le_of_eq ?_))
  have ht2 : t ^ 2 = 2 * Real.log n / s := Real.sq_sqrt (by positivity)
  have e : -2 * (s : ℝ) * t ^ 2 / (1 - 0) ^ 2 = -(4 * Real.log n) := by
    rw [ht2]; field_simp; ring
  rw [e, Real.exp_neg, show 4 * Real.log n = Real.log ((n : ℝ) ^ 4) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  ring

-- The good event: for every arm and every `1 ≤ s < n`, the mean of the first `s` rewards is
-- within `√(2 log n / s)` of the mean of the arm.
private def good (X : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ) (n : ℕ) : Set Ω :=
  ⋂ i, ⋂ s ∈ Ico 1 n, {ω | |(∑ k ∈ range s, X i k ω) / s - μ i| ≤ √(2 * Real.log n / s)}

-- The good event is measurable.
private theorem measurableSet_good (hXm : ∀ i s, Measurable (X i s)) (μ : Fin K → ℝ) (n : ℕ) :
    MeasurableSet (good X μ n) :=
  MeasurableSet.iInter fun i ↦ MeasurableSet.biInter (Ico 1 n).countable_toSet fun s _ ↦
    measurableSet_le (continuous_abs.measurable.comp ((measurable_avg hXm i s).sub_const _))
      measurable_const

-- The good event fails with probability at most `2 K (n - 1) / n⁴`, so that `n` times this
-- probability is at most `2 K / n²`.
private theorem mul_measureReal_good_compl_le (hXm : ∀ i s, Measurable (X i s))
    (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1) (hind : ∀ i, iIndepFun (X i) P)
    {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i) (n : ℕ) :
    n * P.real (good X μ n)ᶜ ≤ 2 * K / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsub : (good X μ n)ᶜ ⊆ ⋃ p ∈ (univ : Finset (Fin K)) ×ˢ Ico 1 n,
      {ω | √(2 * Real.log n / p.2) < |(∑ k ∈ range p.2, X p.1 k ω) / p.2 - μ p.1|} := by
    intro ω hω
    simp only [good, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq, not_forall,
      not_le] at hω
    obtain ⟨i, s, hs, h⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact ⟨⟨i, s⟩, hs, h⟩
  have hU := (measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hterm : ∀ p ∈ (univ : Finset (Fin K)) ×ˢ Ico 1 n,
      P.real {ω | √(2 * Real.log n / p.2) < |(∑ k ∈ range p.2, X p.1 k ω) / p.2 - μ p.1|} ≤
        2 / (n : ℝ) ^ 4 := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_Ico] at hp
    exact measureReal_bad_le hXm hX01 hind hμ p.1 hp.2.1 hp.2.2
  have hsum := hU.trans (Finset.sum_le_sum hterm)
  rw [sum_const, Finset.card_product, card_univ, Fintype.card_fin, Nat.card_Ico,
    nsmul_eq_mul] at hsum
  have hcast : ((K * (n - 1) : ℕ) : ℝ) ≤ K * n := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg K)
  calc (n : ℝ) * P.real (good X μ n)ᶜ ≤ n * (((K * (n - 1) : ℕ) : ℝ) * (2 / (n : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ n * (K * n * (2 / (n : ℝ) ^ 4)) := by gcongr
    _ = 2 * K / (n : ℝ) ^ 2 := by field_simp

end Good

/-- **Observed rewards changed by at most $C$ for each arm add at most $4C$ per suboptimal arm to
the regret bound of UCB with enlarged intervals.** Let $K \ge 1$ arms have true rewards
$X_{i,s} \in [0, 1]$, $s = 0, 1, \dots$, independent for each arm $i$, with mean $\mu_i$; let
$\mu^* = \max_i \mu_i$ and $\Delta_i = \mu^* - \mu_i$. Let $n$ be a natural number and $C$ a real
number. The learner sees, as the $s$-th reward of arm $i$, a number $Y_{i,s}$ instead of $X_{i,s}$,
where the $Y_{i,s}$ may depend on the outcome in any way, subject to
$\sum_{s < n} |Y_{i,s} - X_{i,s}| \le C$ for every arm and every outcome. Let $A_0, A_1, \dots$ be
random arms, measurable for $t < n$, and write $N_i(t)$ for the number of rounds $u < t$ with
$A_u = i$. The index of arm $i$ before round $t$ is $1$ if $N_i(t) = 0$, and otherwise
$$U_i(t) = \frac{1}{N_i(t)} \sum_{s < N_i(t)} Y_{i,s} + \sqrt{\frac{2 \log n}{N_i(t)}} +
\frac{C}{N_i(t)}.$$
Suppose that each round $t < n$ plays an arm of largest index, with any rule for ties. Then, with
the natural logarithm and $x / 0 = 0$:

1. for every arm $i$ with $\Delta_i > 0$, $N_i(n)$ is integrable and
   $E[N_i(n)] \le 8 \log n / \Delta_i^2 + 4C / \Delta_i + 1 + 2K/n^2$;
2. the regret $\sum_{t < n} (\mu^* - \mu_{A_t})$ for the true means is integrable and its
   expectation is at most
   $\sum_{i : \Delta_i > 0} (8 \log n / \Delta_i + \Delta_i) + 4C \, m + 2K/n^2$, where $m$ is
   the number of arms $i$ with $\Delta_i > 0$.

Source: derived here. Background: T. Lykouris, V. Mirrokni and R. Paes Leme, *Stochastic Bandits
Robust to Adversarial Corruptions*, STOC 2018 (not read; unverified); A. Gupta, T. Koren and
K. Talwar, *Better Algorithms for Stochastic Bandits with Adversarial Corruptions*, COLT 2019 (not
read; unverified). -/
theorem corruptedUCB_regret_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} [NeZero K] {X : Fin K → ℕ → Ω → ℝ}
    (hXm : ∀ i s, Measurable (X i s)) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ i, iIndepFun (X i) P) {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i)
    (n : ℕ) {C : ℝ} (Y : Fin K → ℕ → Ω → ℝ) (hY : ∀ i ω, ∑ s ∈ range n, |Y i s ω - X i s ω| ≤ C)
    {A : ℕ → Ω → Fin K} (hA : ∀ t < n, Measurable (A t)) :
    let N : Fin K → ℕ → Ω → ℕ := fun i t ω ↦ #{u ∈ range t | A u ω = i}
    let U : Fin K → ℕ → Ω → ℝ := fun i t ω ↦
      if N i t ω = 0 then 1 else
        (∑ s ∈ range (N i t ω), Y i s ω) / N i t ω + √(2 * Real.log n / N i t ω) + C / N i t ω
    let μs := univ.sup' univ_nonempty μ
    (∀ t < n, ∀ ω j, U j t ω ≤ U (A t ω) t ω) →
      (∀ i, μ i < μs → Integrable (fun ω ↦ (N i n ω : ℝ)) P ∧
        ∫ ω, (N i n ω : ℝ) ∂P ≤
          8 * Real.log n / (μs - μ i) ^ 2 + 4 * C / (μs - μ i) + 1 + 2 * K / n ^ 2) ∧
      Integrable (fun ω ↦ ∑ t ∈ range n, (μs - μ (A t ω))) P ∧
        ∫ ω, ∑ t ∈ range n, (μs - μ (A t ω)) ∂P ≤
          ∑ i with μ i < μs, (8 * Real.log n / (μs - μ i) + (μs - μ i)) +
            4 * C * ((#{i | μ i < μs} : ℕ) : ℝ) + 2 * K / n ^ 2 := by
  intro N U μs hplay
  have : IsProbabilityMeasure P := (hind 0).isProbabilityMeasure
  have hμ01 : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rw [← hμ i 0]
    refine ⟨integral_nonneg fun ω ↦ (hX01 i 0 ω).1, ?_⟩
    calc ∫ ω, X i 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (hX01 i 0 ω).1) (integrable_const 1)
            (ae_of_all _ fun ω ↦ (hX01 i 0 ω).2)
      _ = 1 := by simp
  have hμs1 : μs ≤ 1 := Finset.sup'_le _ _ fun i _ ↦ (hμ01 i).2
  have hμle : ∀ i, μ i ≤ μs := fun i ↦ Finset.le_sup' μ (mem_univ i)
  set G := good X μ n with hG
  have hGm : MeasurableSet G := measurableSet_good hXm μ n
  have hGc := mul_measureReal_good_compl_le hXm hX01 hind hμ n
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hC : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (hY 0 (Classical.arbitrary Ω))
  -- On the good event, the pull counts are bounded run by run.
  have hpath : ∀ ω ∈ G, ∀ i, μ i < μs →
      (N i n ω : ℝ) ≤ 8 * Real.log n / (μs - μ i) ^ 2 + 4 * C / (μs - μ i) + 1 := by
    intro ω hω i hi
    have hgood : ∀ i, ∀ s, 1 ≤ s → s < n →
        |(∑ k ∈ range s, X i k ω) / s - μ i| ≤ √(2 * Real.log n / s) := by
      intro i s hs hsn
      simp only [hG, good, Set.mem_iInter, Set.mem_ofPred_eq] at hω
      exact hω i s (Finset.mem_Ico.2 ⟨hs, hsn⟩)
    exact plays_le_of_good (fun i k ↦ X i k ω) (fun i k ↦ Y i k ω) μ (fun i ↦ (hμ01 i).2) n
      (fun i ↦ hY i ω) (fun t ↦ A t ω) (fun t ht j ↦ hplay t ht ω j) hgood hi
  -- Measurability and bounds of the pull counts and of the regret.
  have hNe : ∀ i ω, (N i n ω : ℝ) = ∑ u ∈ range n, if A u ω = i then (1 : ℝ) else 0 :=
    fun i ω ↦ Finset.natCast_card_filter _ _
  have hNm : ∀ i, Measurable fun ω ↦ (N i n ω : ℝ) := fun i ↦ by
    simp_rw [hNe]
    exact Finset.measurable_sum _ fun u hu ↦
      Measurable.ite (hA u (Finset.mem_range.1 hu) (measurableSet_singleton i)) measurable_const
        measurable_const
  have hNle : ∀ i ω, (N i n ω : ℝ) ≤ n := fun i ω ↦ by
    have : N i n ω ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hNint : ∀ i, Integrable (fun ω ↦ (N i n ω : ℝ)) P := fun i ↦
    (integrable_const (n : ℝ)).mono' (hNm i).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hNle i ω)
  have hint1 : Integrable (Gᶜ.indicator fun _ ↦ (n : ℝ)) P :=
    (integrable_const (n : ℝ)).indicator hGm.compl
  have hind1 : ∫ ω, Gᶜ.indicator (fun _ ↦ (n : ℝ)) ω ∂P = n * P.real Gᶜ := by
    rw [integral_indicator_const _ hGm.compl, smul_eq_mul, mul_comm]
  refine ⟨fun i hi ↦ ⟨hNint i, ?_⟩, ?_⟩
  · -- The pull count of a suboptimal arm.
    set B := 8 * Real.log n / (μs - μ i) ^ 2 + 4 * C / (μs - μ i) + 1 with hB
    have hΔ : 0 < μs - μ i := sub_pos.2 hi
    have hB0 : 0 ≤ B := by positivity
    have hle : ∀ ω, (N i n ω : ℝ) ≤ B + Gᶜ.indicator (fun _ ↦ (n : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hpath ω hω i hi
      · rw [Set.indicator_of_mem hω]; linarith [hNle i ω]
    calc ∫ ω, (N i n ω : ℝ) ∂P ≤ ∫ ω, (B + Gᶜ.indicator (fun _ ↦ (n : ℝ)) ω) ∂P :=
          integral_mono (hNint i) ((integrable_const B).add hint1) hle
      _ = B + n * P.real Gᶜ := by rw [integral_add (integrable_const B) hint1, hind1]; simp
      _ ≤ B + 2 * K / n ^ 2 := by linarith
  · -- The regret.
    have hRe : ∀ ω, ∑ t ∈ range n, (μs - μ (A t ω)) = ∑ i, (N i n ω : ℝ) * (μs - μ i) := by
      intro ω
      rw [← Finset.sum_fiberwise (range n) (fun t ↦ A t ω) (fun t ↦ μs - μ (A t ω))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.1 ht).2], sum_const,
        nsmul_eq_mul]
    have hRm : Measurable fun ω ↦ ∑ t ∈ range n, (μs - μ (A t ω)) :=
      Finset.measurable_sum _ fun t ht ↦ measurable_const.sub
        ((measurable_of_countable μ).comp (hA t (Finset.mem_range.1 ht)))
    have hRle : ∀ ω, ∑ t ∈ range n, (μs - μ (A t ω)) ≤ n := fun ω ↦ by
      calc ∑ t ∈ range n, (μs - μ (A t ω)) ≤ ∑ _t ∈ range n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ by linarith [(hμ01 (A t ω)).1]
        _ = n := by simp
    have hR0 : ∀ ω, 0 ≤ ∑ t ∈ range n, (μs - μ (A t ω)) := fun ω ↦
      Finset.sum_nonneg fun t _ ↦ sub_nonneg.2 (hμle _)
    have hRint : Integrable (fun ω ↦ ∑ t ∈ range n, (μs - μ (A t ω))) P :=
      (integrable_const (n : ℝ)).mono' hRm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hR0 ω)]; exact hRle ω)
    refine ⟨hRint, ?_⟩
    set BR := ∑ i with μ i < μs, (8 * Real.log n / (μs - μ i) + (μs - μ i)) +
      4 * C * ((#{i | μ i < μs} : ℕ) : ℝ) with hBR
    have hBR0 : 0 ≤ BR := by
      have h1 : 0 ≤ ∑ i with μ i < μs, (8 * Real.log n / (μs - μ i) + (μs - μ i)) :=
        Finset.sum_nonneg fun i hi ↦ by
          have : 0 < μs - μ i := sub_pos.2 (Finset.mem_filter.1 hi).2
          positivity
      have h2 : 0 ≤ 4 * C * ((#{i | μ i < μs} : ℕ) : ℝ) := by positivity
      linarith
    -- On the good event the regret is at most `BR`.
    have hgoodR : ∀ ω ∈ G, ∑ t ∈ range n, (μs - μ (A t ω)) ≤ BR := by
      intro ω hω
      rw [hRe]
      have hterm : ∀ i, (N i n ω : ℝ) * (μs - μ i) ≤
          if μ i < μs then 8 * Real.log n / (μs - μ i) + (μs - μ i) + 4 * C else 0 := by
        intro i
        split_ifs with hi
        · have hΔ : 0 < μs - μ i := sub_pos.2 hi
          have h := mul_le_mul_of_nonneg_right (hpath ω hω i hi) hΔ.le
          have e : (8 * Real.log n / (μs - μ i) ^ 2 + 4 * C / (μs - μ i) + 1) * (μs - μ i) =
              8 * Real.log n / (μs - μ i) + (μs - μ i) + 4 * C := by
            field_simp; ring
          linarith
        · have : μs - μ i = 0 := by linarith [hμle i, not_lt.1 hi]
          rw [this]; simp
      calc ∑ i, (N i n ω : ℝ) * (μs - μ i)
          ≤ ∑ i, (if μ i < μs then 8 * Real.log n / (μs - μ i) + (μs - μ i) + 4 * C else 0) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = BR := by
          rw [hBR, ← Finset.sum_filter, Finset.sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
    have hle : ∀ ω, ∑ t ∈ range n, (μs - μ (A t ω)) ≤
        BR + Gᶜ.indicator (fun _ ↦ (n : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hgoodR ω hω
      · rw [Set.indicator_of_mem hω]; linarith [hRle ω]
    calc ∫ ω, ∑ t ∈ range n, (μs - μ (A t ω)) ∂P
        ≤ ∫ ω, (BR + Gᶜ.indicator (fun _ ↦ (n : ℝ)) ω) ∂P :=
          integral_mono hRint ((integrable_const BR).add hint1) hle
      _ = BR + n * P.real Gᶜ := by rw [integral_add (integrable_const BR) hint1, hind1]; simp
      _ ≤ BR + 2 * K / n ^ 2 := by linarith

end Cslib.MachineLearning.Bandit
