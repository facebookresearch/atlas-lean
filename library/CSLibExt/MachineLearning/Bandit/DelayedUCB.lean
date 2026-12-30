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
import CSLibExt.MachineLearning.Bandit.MeansDeviation
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# UCB with delayed rewards

In a stochastic bandit with delayed rewards, the reward of a round is seen only some rounds later.
For UCB with a known horizon, rewards in `[0, 1]` that are independent for each arm, and at most `D`
plays of each arm whose rewards are not yet seen, the expected number of plays of a suboptimal arm
`i` exceeds `8 log n / Δ_i² + 1` by at most `D` (up to `2K / n²`), and the regret exceeds `∑_{Δ_i >
0} (8 log n / Δ_i + Δ_i)` by at most `D ∑_i Δ_i` (up to `2K / n²`).

The rewards are given by a table: the `s`-th reward of arm `i` is `X i s`, and before round `t`
the learner uses the first `S i t` rewards of arm `i`, where `S i t ≤ N i t ≤ S i t + D` and
`N i t` is the number of plays of `i` before round `t`. For a constant delay `D`,
`S i t = N i (t - D)`.

## Statement

* `delayedUCB_regret_le`: the bounds on the expected pull counts and on the regret.

## References

* P. Joulani, A. György and Cs. Szepesvári, *Online Learning under Delayed Feedback*, ICML 2013,
  Theorem 7, and arXiv:1306.0686, Appendix B.1 (not read; unverified)
* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time Analysis of the Multiarmed Bandit Problem*,
  Machine Learning 47, 2002 (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

/-! ### One run on the good event -/

section Pathwise

variable {K : ℕ}

-- The index of the arm `i` before round `t`, computed from its first `S i t` rewards.
private noncomputable def dIndex (x : Fin K → ℕ → ℝ) (S : Fin K → ℕ → ℕ) (n : ℕ) (i : Fin K)
    (t : ℕ) : ℝ :=
  if S i t = 0 then 1 else (∑ s ∈ range (S i t), x i s) / S i t + √(2 * Real.log n / S i t)

-- On the good event, an arm of gap `Δ > 0` is played at most `8 log n / Δ² + D + 1` times.
private theorem count_le_of_good [NeZero K] (x : Fin K → ℕ → ℝ) (μ : Fin K → ℝ)
    (hμ1 : ∀ i, μ i ≤ 1) (n D : ℕ) (a : ℕ → Fin K) (S : Fin K → ℕ → ℕ)
    (hS : ∀ i, ∀ t < n, S i t ≤ Nat.count (a · = i) t ∧ Nat.count (a · = i) t ≤ S i t + D)
    (hplay : ∀ t < n, ∀ j, dIndex x S n j t ≤ dIndex x S n (a t) t)
    (hgood : ∀ i, ∀ s, 1 ≤ s → s < n →
      |(∑ k ∈ range s, x i k) / s - μ i| ≤ √(2 * Real.log n / s))
    {i : Fin K} (hi : μ i < univ.sup' univ_nonempty μ) :
    (Nat.count (a · = i) n : ℝ) ≤
      8 * Real.log n / (univ.sup' univ_nonempty μ - μ i) ^ 2 + D + 1 := by
  set μs := univ.sup' univ_nonempty μ with hμs
  set Δ := μs - μ i with hΔ
  have hΔ0 : 0 < Δ := sub_pos.2 hi
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hB0 : 0 ≤ 8 * Real.log n / Δ ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos (Nat.count (a · = i) n) with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  -- The last round `t < n` that plays `i` is the play of index `N_i(n) - 1`.
  have hm : Nat.count (a · = i) n - 1 < Nat.count (a · = i) n := by omega
  have hfin : ∀ hf : (Set.ofPred (a · = i)).Finite,
      Nat.count (a · = i) n - 1 < #hf.toFinset := fun hf ↦
    hm.trans_le (Nat.count_le_card hf n)
  set t := Nat.nth (a · = i) (Nat.count (a · = i) n - 1) with ht
  have htn : t < n := Nat.nth_lt_of_lt_count hm
  have hat : a t = i := Nat.nth_mem _ hfin
  have hlast : Nat.count (a · = i) n = Nat.count (a · = i) t + 1 := by
    rw [ht, Nat.count_nth hfin]
    omega
  obtain ⟨hSN, hND⟩ := hS i t htn
  have hcount : (Nat.count (a · = i) n : ℝ) ≤ S i t + D + 1 := by
    rw [hlast]; push_cast; exact_mod_cast Nat.add_le_add_right hND 1
  rcases Nat.eq_zero_or_pos (S i t) with hS0 | hS1
  · rw [hS0, Nat.cast_zero] at hcount; linarith
  -- The played arm has a known reward, and its index is at most `μ_i + 2√(2 log n / S)`.
  have hSn : S i t < n := lt_of_le_of_lt (hSN.trans (Nat.count_le _)) htn
  set s := S i t with hs
  have hsR : (0 : ℝ) < s := by exact_mod_cast hS1
  set b := √(2 * Real.log n / s) with hb
  have hUi : dIndex x S n i t ≤ μ i + 2 * b := by
    unfold dIndex
    split_ifs with h0
    · omega
    have := hgood i s hS1 hSn
    rw [abs_le] at this
    linarith
  -- The best arm has index at least `μ*`.
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup' univ_nonempty μ
  have hUc : μs ≤ dIndex x S n c t := by
    unfold dIndex
    split_ifs with hc0
    · rw [hμs, hc]; exact hμ1 c
    · have hc1 : 1 ≤ S c t := Nat.one_le_iff_ne_zero.2 hc0
      have hcn : S c t < n := lt_of_le_of_lt ((hS c t htn).1.trans (Nat.count_le _)) htn
      have := hgood c (S c t) hc1 hcn
      rw [abs_le] at this
      rw [hμs, hc]
      linarith
  have hbest := hplay t htn c
  rw [hat] at hbest
  have hΔb : Δ ≤ 2 * b := by linarith
  have hb2 : b ^ 2 = 2 * Real.log n / s := Real.sq_sqrt (by positivity)
  have hsq : Δ ^ 2 ≤ 4 * (2 * Real.log n / s) := by
    rw [← hb2]; nlinarith
  have hsle : (s : ℝ) ≤ 8 * Real.log n / Δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e : 4 * (2 * Real.log n / s) * s = 8 * Real.log n := by field_simp; ring
    nlinarith
  linarith

end Pathwise

/-- **UCB with a known horizon $n$, rewards in $[0, 1]$ independent for each arm, and at most $D$
plays of each arm whose rewards are not yet known: the bound on the expected regret grows by at most
$D$ times the sum of the gaps.** Let $K \ge 1$ arms have rewards $X_{i,s} \in [0, 1]$, $s = 0, 1,
\dots$, independent for each arm $i$, with mean $\mu_i$; let $\mu^* = \max_i \mu_i$ and $\Delta_i =
\mu^* - \mu_i$. Let $n$ and $D$ be natural numbers, and let $A_0, A_1, \dots$ be random arms, each
measurable. Write $N_i(t)$ for the number of rounds $u < t$ with $A_u = i$, and let $S_i(t)$ be
numbers with $S_i(t) \le N_i(t) \le S_i(t) + D$ for every arm $i$ and every round $t < n$: before
round $t$, the first $S_i(t)$ rewards of arm $i$ are known, and at most $D$ of its plays are not.
The index of arm $i$ before round $t$ is $1$ if $S_i(t) = 0$, and otherwise $$U_i(t) =
\frac{1}{S_i(t)} \sum_{s < S_i(t)} X_{i,s} + \sqrt{\frac{2 \log n}{S_i(t)}}.$$ Suppose that each
round $t < n$ plays an arm of largest index, with any rule for ties. Then, with the natural
logarithm and $x / 0 = 0$:
1. for every arm $i$ with $\Delta_i > 0$, $N_i(n)$ is integrable and
   $E[N_i(n)] \le 8 \log n / \Delta_i^2 + D + 1 + 2K/n^2$;
2. the regret $\sum_{t < n} (\mu^* - \mu_{A_t})$ is integrable and its expectation is at most
   $\sum_{i : \Delta_i > 0} (8 \log n / \Delta_i + \Delta_i) + D \sum_i \Delta_i + 2K/n^2$.

Source: items 1 and 2 are the variant with a known horizon, with the index $\sqrt{2 \log n / s}$, of
Theorem 7 of P. Joulani, A. György and Cs. Szepesvári, *Online Learning under Delayed Feedback*,
ICML 2013, Section 4 (not read; unverified), for UCB1 run on the first $S_i(t)$ observed rewards of
each arm, which bounds the expected regret by $\sum_{i : \Delta_i > 0} (8 \log n / \Delta_i + 3.5
\Delta_i) + \sum_i \Delta_i E[G_i]$ with $G_i = \max_t (N_i(t) - S_i(t))$, at most $D$ here; its
proof, arXiv:1306.0686, Appendix B.1 (not read; unverified), bounds the expected plays of a
suboptimal arm by $8 \log n / \Delta_i^2 + 1 + E[G_i] + 2\zeta(3)$. For $D = 0$, a bound of this
form for the index with $\sqrt{2 \log t / s}$ at round $t$ is in P. Auer, N. Cesa-Bianchi and P.
Fischer, *Finite-time Analysis of the Multiarmed Bandit Problem*, Machine Learning 47, 2002 (not
read; unverified), there with $\pi^2/3$ in place of $2K/n^2$ in item 1 and with $(\pi^2/3) \sum_i
\Delta_i$ in place of $2K/n^2$ in item 2. Derived here: the constants of this variant, $\Delta_i$
and $2K/n^2$, with the proof. -/
theorem delayedUCB_regret_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} [NeZero K] {X : Fin K → ℕ → Ω → ℝ}
    (hXm : ∀ i s, Measurable (X i s)) (hX01 : ∀ i s ω, X i s ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ i, iIndepFun (X i) P) {μ : Fin K → ℝ} (hμ : ∀ i s, ∫ ω, X i s ω ∂P = μ i)
    (n D : ℕ) {A : ℕ → Ω → Fin K} (hA : ∀ t, Measurable (A t)) (S : Fin K → ℕ → Ω → ℕ) :
    let N : Fin K → ℕ → Ω → ℕ := fun i t ω ↦ #{u ∈ range t | A u ω = i}
    let U : Fin K → ℕ → Ω → ℝ := fun i t ω ↦
      if S i t ω = 0 then 1 else
        (∑ s ∈ range (S i t ω), X i s ω) / S i t ω + √(2 * Real.log n / S i t ω)
    let μs := univ.sup' univ_nonempty μ
    (∀ i, ∀ t < n, ∀ ω, S i t ω ≤ N i t ω ∧ N i t ω ≤ S i t ω + D) →
    (∀ t < n, ∀ ω j, U j t ω ≤ U (A t ω) t ω) →
      (∀ i, μ i < μs → Integrable (fun ω ↦ (N i n ω : ℝ)) P ∧
        ∫ ω, (N i n ω : ℝ) ∂P ≤ 8 * Real.log n / (μs - μ i) ^ 2 + D + 1 + 2 * K / n ^ 2) ∧
      Integrable (fun ω ↦ ∑ t ∈ range n, (μs - μ (A t ω))) P ∧
        ∫ ω, ∑ t ∈ range n, (μs - μ (A t ω)) ∂P ≤
          ∑ i with μ i < μs, (8 * Real.log n / (μs - μ i) + (μs - μ i)) +
            D * ∑ i, (μs - μ i) + 2 * K / n ^ 2 := by
  intro N U μs hS hplay
  have hμ01 : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rw [← hμ i 0]
    refine ⟨integral_nonneg fun ω ↦ (hX01 i 0 ω).1, ?_⟩
    calc ∫ ω, X i 0 ω ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (hX01 i 0 ω).1) (integrable_const 1)
            (ae_of_all _ fun ω ↦ (hX01 i 0 ω).2)
      _ = 1 := by simp
  have hμs1 : μs ≤ 1 := Finset.sup'_le _ _ fun i _ ↦ (hμ01 i).2
  have hμle : ∀ i, μ i ≤ μs := fun i ↦ Finset.le_sup' μ (mem_univ i)
  -- The event where every mean of first rewards is near the mean of its arm.
  obtain ⟨G, hGm, hGnear, hGP⟩ := exists_event_means_near hXm hX01 hind hμ n
  have hGc : n * P.real Gᶜ ≤ 2 * K / (n : ℝ) ^ 2 := by
    rw [Fintype.card_fin] at hGP
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) * P.real Gᶜ ≤ n * (2 * K / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hGP hnR.le
      _ = 2 * K / (n : ℝ) ^ 2 := by field_simp
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- On the good event, the pull counts are bounded run by run.
  have hNc : ∀ i t ω, N i t ω = Nat.count (fun u ↦ A u ω = i) t := fun i t ω ↦
    (Nat.count_eq_card_filter_range _ t).symm
  have hpath : ∀ ω ∈ G, ∀ i, μ i < μs →
      (N i n ω : ℝ) ≤ 8 * Real.log n / (μs - μ i) ^ 2 + D + 1 := by
    intro ω hω i hi
    rw [hNc]
    exact count_le_of_good (fun i k ↦ X i k ω) μ (fun i ↦ (hμ01 i).2) n D (fun t ↦ A t ω)
      (fun i t ↦ S i t ω) (fun i t ht ↦ by rw [← hNc]; exact hS i t ht ω)
      (fun t ht j ↦ hplay t ht ω j) (hGnear ω hω) hi
  -- Measurability and bounds of the pull counts and of the regret.
  have hNe : ∀ i ω, (N i n ω : ℝ) = ∑ u ∈ range n, if A u ω = i then (1 : ℝ) else 0 :=
    fun i ω ↦ Finset.natCast_card_filter _ _
  have hNm : ∀ i, Measurable fun ω ↦ (N i n ω : ℝ) := fun i ↦ by
    simp_rw [hNe]
    exact Finset.measurable_sum _ fun u _ ↦
      Measurable.ite (hA u (measurableSet_singleton i)) measurable_const measurable_const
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
    set B := 8 * Real.log n / (μs - μ i) ^ 2 + D + 1 with hB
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
      Finset.measurable_sum _ fun t _ ↦ measurable_const.sub
        ((measurable_of_countable μ).comp (hA t))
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
      D * ∑ i, (μs - μ i) with hBR
    have hBR0 : 0 ≤ BR := by
      have h1 : 0 ≤ ∑ i with μ i < μs, (8 * Real.log n / (μs - μ i) + (μs - μ i)) :=
        Finset.sum_nonneg fun i hi ↦ by
          have : 0 < μs - μ i := sub_pos.2 (Finset.mem_filter.1 hi).2
          positivity
      have h2 : 0 ≤ (D : ℝ) * ∑ i, (μs - μ i) :=
        mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (hμle i))
      linarith
    -- On the good event the regret is at most `BR`.
    have hgoodR : ∀ ω ∈ G, ∑ t ∈ range n, (μs - μ (A t ω)) ≤ BR := by
      intro ω hω
      rw [hRe]
      have hterm : ∀ i, (N i n ω : ℝ) * (μs - μ i) ≤
          if μ i < μs then 8 * Real.log n / (μs - μ i) + (μs - μ i) + D * (μs - μ i)
          else D * (μs - μ i) := by
        intro i
        split_ifs with hi
        · have hΔ : 0 < μs - μ i := sub_pos.2 hi
          have h := mul_le_mul_of_nonneg_right (hpath ω hω i hi) hΔ.le
          have e : (8 * Real.log n / (μs - μ i) ^ 2 + D + 1) * (μs - μ i) =
              8 * Real.log n / (μs - μ i) + (μs - μ i) + D * (μs - μ i) := by
            field_simp; ring
          linarith
        · have : μs - μ i = 0 := by linarith [hμle i, not_lt.1 hi]
          rw [this]; simp
      calc ∑ i, (N i n ω : ℝ) * (μs - μ i)
          ≤ ∑ i, (if μ i < μs then 8 * Real.log n / (μs - μ i) + (μs - μ i) + D * (μs - μ i)
            else D * (μs - μ i)) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = BR := by
          rw [hBR, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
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
