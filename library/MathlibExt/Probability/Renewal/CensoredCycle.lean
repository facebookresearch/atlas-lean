/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Censoring a marked run by the number of completed cycles -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

namespace ProbabilityTheory.StoppedCycle

/-- With `n` completed returns, a scalar additive observation of the run is the sum of the
terminal mark `X 0` and the return marks `X 1,…,X n`. The terminal mark is indexed first only
for summation; it is the last cycle in chronological order.

Sources:
- Klobusicky, Fricks and Kramer, [§4.4 and §5.1, (64)](https://arxiv.org/abs/2007.02169). -/
noncomputable def markedTotal {Ω : Type*} (X : ℕ → Ω → ℝ) (z : ℕ × Ω) : ℝ :=
  ∑ i ∈ range (z.1 + 1), X i z.2

private theorem mark_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : ℕ → Ω → ℝ)
    (h : ∀ i, Integrable (X i) μ) (hid : ∀ i, IdentDistrib (X (i + 1)) (X 1) μ μ) (n : ℕ) :
    (∫ ω, markedTotal X (n, ω) ∂μ) = (n : ℝ) * μ[X 1] + μ[X 0] := by
  change (∫ ω, ∑ i ∈ range (n + 1), X i ω ∂μ) = _
  rw [integral_finsetSum _ (fun i _ ↦ h i), sum_range_succ']
  simp only [fun i ↦ (hid i).integral_eq, sum_const, card_range, nsmul_eq_mul]

private theorem mark_square {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (h : ∀ i, MemLp (X i) 2 μ)
    (hi : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) (hd : ∀ i, IdentDistrib (X (i + 1)) (X 1) μ μ)
    (hc : μ[X 1] = 0) (n : ℕ) :
    (∫ ω, (markedTotal X (n, ω)) ^ 2 ∂μ) = n * Var[X 1; μ] + (∫ ω, (X 0 ω) ^ 2 ∂μ) := by
  let s := range (n + 1)
  have hsum : MemLp (fun ω ↦ markedTotal X (n, ω)) 2 μ := memLp_finsetSum s (fun i _ ↦ h i)
  have hvar := IndepFun.variance_sum (s := s) (fun i _ ↦ h i) (fun i _ j _ hij ↦ hi i j hij)
  have he : (∑ i ∈ s, X i) = fun ω ↦ markedTotal X (n, ω) := by
    funext ω; simp [s, markedTotal]
  rw [he, variance_eq_sub hsum] at hvar
  change (∫ ω, (markedTotal X (n, ω)) ^ 2 ∂μ) - (∫ ω, markedTotal X (n, ω) ∂μ) ^ 2 =
    ∑ i ∈ range (n + 1), Var[X i; μ] at hvar
  rw [mark_mean X (fun i ↦ (h i).integrable (by norm_num)) hd, hc, mul_zero, zero_add,
    sum_range_succ'] at hvar
  simp only [fun i ↦ (hd i).variance_eq, sum_const, card_range, nsmul_eq_mul] at hvar
  rw [variance_eq_sub (h 0)] at hvar
  change _ - _ = _ + ((∫ ω, (X 0 ω) ^ 2 ∂μ) - μ[X 0] ^ 2) at hvar
  linarith

private theorem integrated_tail {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℕ} {μ : Measure Ω}
    [SFinite μ] {F : ℕ × Ω → ℝ}
    (hF : Integrable F (ν.prod μ)) (k : ℕ) :
    (∫ z in {z : ℕ × Ω | k < z.1}, F z ∂ν.prod μ) =
      ∫ n in Set.Ioi k, ∫ ω, F (n, ω) ∂μ ∂ν := by
  have hm : MeasurableSet {z : ℕ × Ω | k < z.1} := measurable_fst measurableSet_Ioi
  rw [← integral_indicator hm, integral_prod _ (hF.indicator hm),
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with n
  by_cases hn : k < n <;> simp [Set.indicator, hn]

private theorem tail_ratio {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hi : Integrable (fun n : ℕ ↦ (n : ℝ)) ν) (hw : ∀ k : ℕ, 0 < ν.real (Set.Ioi k))
    (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun k : ℕ ↦ (∫ n in Set.Ioi k, (n : ℝ) * a + b ∂ν) /
      (∫ n in Set.Ioi k, (n : ℝ) * c + d ∂ν)) atTop (𝓝 (a / c)) := by
  let W (k : ℕ) := ν.real (Set.Ioi k)
  let U (k : ℕ) := ∫ n in Set.Ioi k, (n : ℝ) ∂ν
  have bound (k : ℕ) : W k * (k + 1 : ℝ) ≤ U k := by
    have h := setIntegral_mono_on (μ := ν) (s := Set.Ioi k)
      (integrable_const (k + 1 : ℝ)).integrableOn hi.integrableOn measurableSet_Ioi
      (fun (n : ℕ) (hn : k < n) ↦ (show (k : ℝ) + 1 ≤ n by exact_mod_cast hn))
    simpa only [setIntegral_const, smul_eq_mul] using h
  have pos (k : ℕ) : 0 < U k := lt_of_lt_of_le (mul_pos (hw k) (by positivity)) (bound k)
  have hz : Tendsto (fun k : ℕ ↦ W k / U k) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ div_nonneg (hw k).le (pos k).le) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (div_le_div_iff₀ (pos k) (by positivity)).2 (by simpa using bound k)
  have law (a b : ℝ) (k : ℕ) : (∫ n in Set.Ioi k, (n : ℝ) * a + b ∂ν) = U k * a + W k * b := by
    rw [integral_add (hi.mul_const a).integrableOn (integrable_const b), integral_mul_const,
      setIntegral_const, smul_eq_mul]
  have H (a b : ℝ) : Tendsto (fun k : ℕ ↦ a + W k / U k * b) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (hz.mul_const b)
  refine ((H a b).div (H c d) hc).congr fun k ↦ ?_
  rw [law, law]
  change (a + W k / U k * b) / (c + W k / U k * d) = _
  have hu := (pos k).ne'
  rw [show a + W k / U k * b = (U k * a + W k * b) / U k by field_simp [hu],
    show c + W k / U k * d = (U k * c + W k * d) / U k by field_simp [hu]]
  exact div_div_div_cancel_right₀ (pos k).ne' _ _

/-- A run is drawn from the product of a count law `ν` on the naturals and a cycle-mark law `μ`,
with finite mean count and positive probability above every threshold. Index zero is the terminal
cycle; indices `1,2,…` are the returns. The duration `T i` and displacement `M i` of each mark are
square-integrable; the pairs are pairwise independent, and the return pairs are identically
distributed. Assume positive mean return time. The run totals and the squared residual at the
return speed `v = E[M 1]/E[T 1]` are integrable under the product law. Censoring by `count > k`,
the population displacement/time ratio tends to `v`, and the squared-residual/twice-time ratio
tends to the variance of a centered return displacement divided by twice its mean duration.
The terminal mark need not have the return distribution. Independence here is between the count
and the *conditional* return and terminal marks, not the unconditional increments that stop a run.

Sources:
- Klobusicky, Fricks and Kramer, [§5.2, (74)–(75), (78)–(79)](https://arxiv.org/abs/2007.02169).
  The proof works for any integrable count law with unbounded support, including the geometric. -/
theorem censored_transport {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (C : ℕ → Ω → ℝ × ℝ)
    (hN : Integrable (fun n : ℕ ↦ (n : ℝ)) ν) (hTail : ∀ k : ℕ, 0 < ν.real (Set.Ioi k))
    (hI : ∀ i j, i ≠ j → IndepFun (C i) (C j) μ) (hD : ∀ i, IdentDistrib (C (i + 1)) (C 1) μ μ)
    (ht : ∀ i, MemLp (fun ω ↦ (C i ω).1) 2 μ) (hm : ∀ i, MemLp (fun ω ↦ (C i ω).2) 2 μ)
    (hp : 0 < ∫ ω, (C 1 ω).1 ∂μ) :
    let T := fun i ω ↦ (C i ω).1
    let M := fun i ω ↦ (C i ω).2
    let v := μ[M 1] / μ[T 1]
    let R := fun i ω ↦ M i ω - v * T i ω
    Integrable (markedTotal T) (ν.prod μ) → Integrable (markedTotal M) (ν.prod μ) →
    Integrable (fun z ↦ (markedTotal M z - v * markedTotal T z) ^ 2) (ν.prod μ) →
    Tendsto (fun k : ℕ ↦ (∫ z in {z : ℕ × Ω | k < z.1}, markedTotal M z ∂ν.prod μ) /
      (∫ z in {z : ℕ × Ω | k < z.1}, markedTotal T z ∂ν.prod μ)) atTop (𝓝 v) ∧
    Tendsto (fun k : ℕ ↦ (∫ z in {z : ℕ × Ω | k < z.1},
      (markedTotal M z - v * markedTotal T z) ^ 2 ∂ν.prod μ) /
      (2 * ∫ z in {z : ℕ × Ω | k < z.1}, markedTotal T z ∂ν.prod μ)) atTop
      (𝓝 (Var[R 1; μ] / (2 * μ[T 1]))) := by
  intro T M v R it im ir
  have dt (i) : IdentDistrib (T (i + 1)) (T 1) μ μ := (hD i).comp measurable_fst
  have dm (i) : IdentDistrib (M (i + 1)) (M 1) μ μ := (hD i).comp measurable_snd
  have mt := mark_mean T (fun i ↦ (ht i).integrable (by norm_num)) dt
  have mm := mark_mean M (fun i ↦ (hm i).integrable (by norm_num)) dm
  have rg : Measurable (fun z : ℝ × ℝ ↦ z.2 - v * z.1) := by fun_prop
  have r₀ : μ[R 1] = 0 := by
    change (∫ ω, M 1 ω - v * T 1 ω ∂μ) = 0
    rw [integral_sub ((hm 1).integrable (by norm_num))
      (((ht 1).integrable (by norm_num)).const_mul v), integral_const_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have mr := mark_square R (fun i ↦ (hm i).sub ((ht i).const_mul v))
    (fun i j hij ↦ (hI i j hij).comp rg rg) (fun i ↦ (hD i).comp rg) r₀
  have er (z : ℕ × Ω) : markedTotal M z - v * markedTotal T z = markedTotal R z := by
    simp only [markedTotal, R, sum_sub_distrib, Finset.mul_sum]
  constructor
  · simpa only [integrated_tail im, integrated_tail it, mm, mt] using
      (show Tendsto _ _ _ from tail_ratio hN hTail μ[M 1] μ[M 0] μ[T 1] μ[T 0] hp.ne')
  · have h := (tail_ratio hN hTail (Var[R 1; μ]) (∫ ω, (R 0 ω) ^ 2 ∂μ)
      μ[T 1] μ[T 0] hp.ne').div_const 2
    convert h using 1
    · funext k
      rw [integrated_tail ir k, integrated_tail it k]
      simp only [er, mr, mt]
      ring
    · congr 1
      ring

/-- For a geometric count `N` of returns with per-cycle termination probability `0 < p < 1`,
`N` has finite mean, every survival event `N > k` has positive probability, and the mean number
of cycles including the terminal cycle is `E[N+1] = 1/p`.

Sources:
- Klobusicky, Fricks and Kramer, [Proposition 1, (69)](https://arxiv.org/abs/2007.02169). -/
theorem geometric_cycle_count (p : unitInterval) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) ∧
      (∀ k : ℕ, 0 < (geometricMeasure p).real (Set.Ioi k)) ∧
      (∫ n : ℕ, (n : ℝ) + 1 ∂geometricMeasure p) = 1 / p := by
  have h₀ : p ≠ 0 := fun e ↦ hp.ne' (congrArg Subtype.val e)
  have h₁ : p ≠ 1 := fun e ↦ hp'.ne (congrArg Subtype.val e)
  have hnorm : ‖1 - (p : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hp')]; linarith
  have series := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_right (p : ℝ)
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) (geometricMeasure p) := by
    apply (integrable_geometricMeasure_iff h₀).2
    refine series.summable.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]; ring
  refine ⟨hint, fun k ↦ lt_of_lt_of_le (geometricMeasure_real_singleton_pos h₀ h₁ (k + 1))
    (measureReal_mono (Set.singleton_subset_iff.mpr (Nat.lt_succ_self k))), ?_⟩
  have hsum : (∫ n : ℕ, (n : ℝ) ∂geometricMeasure p) = (1 - p) / (1 - (1 - p)) ^ 2 * p := by
    rw [integral_geometricMeasure h₀]
    convert series.tsum_eq using 1
    congr 1; funext n; change _ * _ = _; ring
  rw [integral_add hint (integrable_const (1 : ℝ)), hsum, integral_const]
  simp only [probReal_univ, one_smul, sub_sub_cancel]
  field_simp [hp.ne']
  ring

end ProbabilityTheory.StoppedCycle
