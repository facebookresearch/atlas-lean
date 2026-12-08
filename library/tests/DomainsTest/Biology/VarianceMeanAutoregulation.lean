/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.VarianceMeanAutoregulation
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tests for variance-to-mean ratio and autoregulation of a single gene

Three finitely supported instances exercise the main theorem: a two-point law with
`VMR = 1 / 3` and nonincreasing relative growth rate (sub-Poisson case), a four-point law
with `VMR = 58 / 45` and non-monotone relative growth rate (super-Poisson case), and a
three-point law with `VMR = 1` where the relative growth rate rises and then falls (both
autoregulation signs at different levels). An infinitely supported geometric law with
`VMR = 2` exercises nondecreasing growth, its equality case and positive autoregulation.
An infinitely supported Poisson law with constant growth exercises both unit-VMR equality
cases. Two corollaries derive strict super- and sub-Poisson conclusions from strict
monotonicity somewhere.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285.
-/

@[expose] public section

namespace DomainsTest.Biology.VarianceMeanAutoregulation

open WantedExt.Biology.VarianceMeanAutoregulationWanted

/-- Birth rates for the two-point instance: `h 1 = 2`, `h n = 0` for `n ≥ 2`. -/
private noncomputable def fA : ℕ → ℝ := fun n => if n = 1 then 2 else 0

/-- Degradation rates for the two-point instance. -/
private noncomputable def gA : ℕ → ℝ := fun _ => 1

/-- Stationary law for the two-point instance: masses `1 / 3`, `2 / 3` at `0`, `1`. -/
private noncomputable def PA : ℕ → ℝ :=
  fun n => if n = 0 then 1 / 3 else if n = 1 then 2 / 3 else 0

private theorem outsideA2 (b : ℕ) (hb : b ∉ Finset.range 2) : PA b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  simp [PA, hb0, hb1]

private theorem hA_sum : ∑' n, PA n = 1 := by
  have h : HasSum PA 1 := by
    have h2 : HasSum PA (∑ i ∈ Finset.range 2, PA i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => outsideA2 b hb)
    rw [show (∑ i ∈ Finset.range 2, PA i) = 1 from by
      norm_num [Finset.sum_range_succ, PA]] at h2
    exact h2
  exact h.tsum_eq

private theorem hA_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PA n) (2 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PA n)
      (∑ i ∈ Finset.range 2, (i : ℝ) * PA i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
      rw [outsideA2 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 2, (i : ℝ) * PA i) = 2 / 3 from by
    norm_num [Finset.sum_range_succ, PA]] at h2
  exact h2

private theorem hA_mean : statMean PA = 2 / 3 := by
  simp only [statMean]
  exact hA_hasMean.tsum_eq

private theorem hA_Mean : Summable (fun n : ℕ => (n : ℝ) * PA n) :=
  hA_hasMean.summable

private theorem hA_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PA n) (2 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PA n)
      (∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 * PA i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
      rw [outsideA2 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 * PA i) = 2 / 3 from by
    norm_num [Finset.sum_range_succ, PA]] at h2
  exact h2

private theorem hA_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PA n) :=
  hA_hasSecond.summable

private theorem hA_var : statVariance PA = 2 / 9 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 2 / 3) ^ 2 * PA n)) (2 / 9) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 2 / 3) ^ 2 * PA n))
        (∑ i ∈ Finset.range 2, (((i : ℝ) - 2 / 3) ^ 2 * PA i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
        rw [outsideA2 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 2, (((i : ℝ) - 2 / 3) ^ 2 * PA i)) = 2 / 9 from by
      norm_num [Finset.sum_range_succ, PA]] at h2
    exact h2
  simp only [statVariance, hA_mean]
  exact h.tsum_eq

private theorem hA_vmr : vmr PA = 1 / 3 := by
  simp only [vmr, hA_mean, hA_var]
  norm_num

private theorem hA_nonneg : ∀ n, 0 ≤ PA n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PA]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PA]
    · simp [PA, hn0, hn1]

private theorem hA_bal : ∀ n, PA (n + 1)
    = PA n * relGrowth fA gA (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PA, fA, gA, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PA, fA, gA, relGrowth]
    · have e1 : PA (n + 1) = 0 := by
        have h10 : n + 1 ≠ 0 := by omega
        have h11 : n + 1 ≠ 1 := by omega
        simp only [PA, ite_eq_right h10, ite_eq_right h11]
      have e2 : PA n = 0 := by simp [PA, hn0, hn1]
      rw [e1, e2]
      simp

private theorem hA_g : ∀ n, 0 < gA (n + 1) := fun n => by norm_num [gA]

private theorem hA_f : ∀ n, 0 ≤ fA (n + 1) := by
  intro n
  by_cases h : n + 1 = 1
  · have e : fA (n + 1) = 2 := by simp only [fA, ite_eq_left h]
    rw [e]
    norm_num
  · simp only [fA, ite_eq_right h, le_refl]

private theorem hA_f1 : 0 < fA 1 := by norm_num [fA]

private theorem hA_thm :
    ((∀ n, relGrowth fA gA (n + 1) ≤ relGrowth fA gA (n + 2)) → 1 ≤ vmr PA) ∧
    ((∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1)) → vmr PA ≤ 1) ∧
    ((∀ n, relGrowth fA gA (n + 1) ≤ relGrowth fA gA (n + 2)) →
      (vmr PA = 1 ↔ ∃ c, ∀ n, relGrowth fA gA (n + 1) = c)) ∧
    ((∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1)) →
      (vmr PA = 1 ↔ ∃ c, ∀ n, relGrowth fA gA (n + 1) = c)) ∧
    (1 < vmr PA → ∃ n, relGrowth fA gA (n + 1) < relGrowth fA gA (n + 2)) ∧
    (vmr PA < 1 → ∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1)) ∧
    (vmr PA = 1 → (∃ c, ∀ n, relGrowth fA gA (n + 1) = c) ∨
      ((∃ n, relGrowth fA gA (n + 1) < relGrowth fA gA (n + 2)) ∧
        (∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1)))) :=
  vmr_autoregulation fA gA PA hA_g hA_f hA_f1 hA_nonneg hA_sum hA_bal hA_Mean hA_Second

private theorem hA_noninc : ∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1) := by
  intro n
  by_cases hn : n = 0
  · subst hn
    norm_num [relGrowth, fA, gA]
  · have e1 : fA (n + 1) = 0 := by
      have h : n + 1 ≠ 1 := by omega
      simp only [fA, ite_eq_right h]
    have e2 : fA (n + 2) = 0 := by
      have h : n + 2 ≠ 1 := by omega
      simp only [fA, ite_eq_right h]
    simp [relGrowth, gA, e1, e2]

/-- The two-point instance is strictly sub-Poisson. -/
example : vmr PA < 1 := by
  rw [hA_vmr]
  norm_num

/-- The two-point instance satisfies the nonincreasing-growth bound. -/
example : vmr PA ≤ 1 := hA_thm.2.1 hA_noninc

/-- The two-point instance has negative autoregulation at some level. -/
example : ∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1) :=
  hA_thm.2.2.2.2.2.1 (by rw [hA_vmr]; norm_num)

/-- Level one witnesses the negative autoregulation directly. -/
example : relGrowth fA gA 2 < relGrowth fA gA 1 := by
  norm_num [relGrowth, fA, gA]

/-- The two-point growth rate is not constant. -/
private theorem hA_notconst : ¬∃ c, ∀ n, relGrowth fA gA (n + 1) = c := by
  intro ⟨c, hc⟩
  have e1 := hc 0
  have e2 := hc 1
  norm_num [relGrowth, fA, gA] at e1 e2
  linarith [e1, e2]

example : ¬∃ c, ∀ n, relGrowth fA gA (n + 1) = c := hA_notconst

/-- The equality case correctly rules out `VMR = 1` for the two-point instance. -/
example : vmr PA ≠ 1 := mt (hA_thm.2.2.2.1 hA_noninc).mp hA_notconst

/-- Birth rates for the four-point instance: `h = (1/2, 1, 6, 0, …)`. -/
private noncomputable def fB : ℕ → ℝ :=
  fun n => if n = 1 then 1 / 2 else if n = 2 then 1 else if n = 3 then 6 else 0

/-- Degradation rates for the four-point instance. -/
private noncomputable def gB : ℕ → ℝ := fun _ => 1

/-- Stationary law for the four-point instance: masses `4/9, 2/9, 1/9, 2/9`. -/
private noncomputable def PB : ℕ → ℝ :=
  fun n => if n = 0 then 4 / 9 else if n = 1 then 2 / 9 else
    if n = 2 then 1 / 9 else if n = 3 then 2 / 9 else 0

private theorem outsideB4 (b : ℕ) (hb : b ∉ Finset.range 4) : PB b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  have hb2 : b ≠ 2 := by omega
  have hb3 : b ≠ 3 := by omega
  simp [PB, hb0, hb1, hb2, hb3]

private theorem hB_sum : ∑' n, PB n = 1 := by
  have h : HasSum PB 1 := by
    have h2 : HasSum PB (∑ i ∈ Finset.range 4, PB i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => outsideB4 b hb)
    rw [show (∑ i ∈ Finset.range 4, PB i) = 1 from by
      norm_num [Finset.sum_range_succ, PB]] at h2
    exact h2
  exact h.tsum_eq

private theorem hB_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PB n) (10 / 9) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PB n)
      (∑ i ∈ Finset.range 4, (i : ℝ) * PB i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
      rw [outsideB4 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 4, (i : ℝ) * PB i) = 10 / 9 from by
    norm_num [Finset.sum_range_succ, PB]] at h2
  exact h2

private theorem hB_mean : statMean PB = 10 / 9 := by
  simp only [statMean]
  exact hB_hasMean.tsum_eq

private theorem hB_Mean : Summable (fun n : ℕ => (n : ℝ) * PB n) :=
  hB_hasMean.summable

private theorem hB_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PB n) (8 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PB n)
      (∑ i ∈ Finset.range 4, (i : ℝ) ^ 2 * PB i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
      rw [outsideB4 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 4, (i : ℝ) ^ 2 * PB i) = 8 / 3 from by
    norm_num [Finset.sum_range_succ, PB]] at h2
  exact h2

private theorem hB_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PB n) :=
  hB_hasSecond.summable

private theorem hB_var : statVariance PB = 116 / 81 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 10 / 9) ^ 2 * PB n)) (116 / 81) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 10 / 9) ^ 2 * PB n))
        (∑ i ∈ Finset.range 4, (((i : ℝ) - 10 / 9) ^ 2 * PB i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
        rw [outsideB4 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 4, (((i : ℝ) - 10 / 9) ^ 2 * PB i)) = 116 / 81 from by
      norm_num [Finset.sum_range_succ, PB]] at h2
    exact h2
  simp only [statVariance, hB_mean]
  exact h.tsum_eq

private theorem hB_vmr : vmr PB = 58 / 45 := by
  simp only [vmr, hB_mean, hB_var]
  norm_num

private theorem hB_nonneg : ∀ n, 0 ≤ PB n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PB]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PB]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PB]
      · by_cases hn3 : n = 3
        · subst hn3
          norm_num [PB]
        · simp [PB, hn0, hn1, hn2, hn3]

private theorem hB_bal : ∀ n, PB (n + 1)
    = PB n * relGrowth fB gB (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PB, fB, gB, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PB, fB, gB, relGrowth]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PB, fB, gB, relGrowth]
      · by_cases hn3 : n = 3
        · subst hn3
          norm_num [PB, fB, gB, relGrowth]
        · have e1 : PB (n + 1) = 0 := by
            have c0 : n + 1 ≠ 0 := by omega
            have c1 : n + 1 ≠ 1 := by omega
            have c2 : n + 1 ≠ 2 := by omega
            have c3 : n + 1 ≠ 3 := by omega
            simp only [PB, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
              ite_eq_right c3]
          have e2 : PB n = 0 := by simp [PB, hn0, hn1, hn2, hn3]
          rw [e1, e2]
          simp

private theorem hB_g : ∀ n, 0 < gB (n + 1) := fun n => by norm_num [gB]

private theorem hB_f : ∀ n, 0 ≤ fB (n + 1) := by
  intro n
  by_cases h1 : n + 1 = 1
  · have e : fB (n + 1) = 1 / 2 := by simp only [fB, ite_eq_left h1]
    rw [e]
    norm_num
  · by_cases h2 : n + 1 = 2
    · have e : fB (n + 1) = 1 := by
        simp only [fB, ite_eq_right h1, ite_eq_left h2]
      rw [e]
      norm_num
    · by_cases h3 : n + 1 = 3
      · have e : fB (n + 1) = 6 := by
          simp only [fB, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [e]
        norm_num
      · simp only [fB, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, le_refl]

private theorem hB_f1 : 0 < fB 1 := by norm_num [fB]

private theorem hB_thm :
    ((∀ n, relGrowth fB gB (n + 1) ≤ relGrowth fB gB (n + 2)) → 1 ≤ vmr PB) ∧
    ((∀ n, relGrowth fB gB (n + 2) ≤ relGrowth fB gB (n + 1)) → vmr PB ≤ 1) ∧
    ((∀ n, relGrowth fB gB (n + 1) ≤ relGrowth fB gB (n + 2)) →
      (vmr PB = 1 ↔ ∃ c, ∀ n, relGrowth fB gB (n + 1) = c)) ∧
    ((∀ n, relGrowth fB gB (n + 2) ≤ relGrowth fB gB (n + 1)) →
      (vmr PB = 1 ↔ ∃ c, ∀ n, relGrowth fB gB (n + 1) = c)) ∧
    (1 < vmr PB → ∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2)) ∧
    (vmr PB < 1 → ∃ n, relGrowth fB gB (n + 2) < relGrowth fB gB (n + 1)) ∧
    (vmr PB = 1 → (∃ c, ∀ n, relGrowth fB gB (n + 1) = c) ∨
      ((∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2)) ∧
        (∃ n, relGrowth fB gB (n + 2) < relGrowth fB gB (n + 1)))) :=
  vmr_autoregulation fB gB PB hB_g hB_f hB_f1 hB_nonneg hB_sum hB_bal hB_Mean hB_Second

/-- The four-point instance is strictly super-Poisson. -/
example : 1 < vmr PB := by
  rw [hB_vmr]
  norm_num

/-- The four-point instance has positive autoregulation at some level. -/
example : ∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2) :=
  hB_thm.2.2.2.2.1 (by rw [hB_vmr]; norm_num)

/-- Levels one and two witness the positive autoregulation directly. -/
example : relGrowth fB gB 1 < relGrowth fB gB 2 ∧
    relGrowth fB gB 2 < relGrowth fB gB 3 := by
  norm_num [relGrowth, fB, gB]

/-- Birth rates for the three-point instance: `h = (2/5, 1, 0, …)`. -/
private noncomputable def fC : ℕ → ℝ :=
  fun n => if n = 1 then 2 / 5 else if n = 2 then 1 else 0

/-- Degradation rates for the three-point instance. -/
private noncomputable def gC : ℕ → ℝ := fun _ => 1

/-- Stationary law for the three-point instance: masses `5/8, 1/4, 1/8`. -/
private noncomputable def PC : ℕ → ℝ :=
  fun n => if n = 0 then 5 / 8 else if n = 1 then 1 / 4 else if n = 2 then 1 / 8 else 0

private theorem outsideC3 (b : ℕ) (hb : b ∉ Finset.range 3) : PC b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  have hb2 : b ≠ 2 := by omega
  simp [PC, hb0, hb1, hb2]

private theorem hC_sum : ∑' n, PC n = 1 := by
  have h : HasSum PC 1 := by
    have h2 : HasSum PC (∑ i ∈ Finset.range 3, PC i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => outsideC3 b hb)
    rw [show (∑ i ∈ Finset.range 3, PC i) = 1 from by
      norm_num [Finset.sum_range_succ, PC]] at h2
    exact h2
  exact h.tsum_eq

private theorem hC_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PC n) (1 / 2) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PC n)
      (∑ i ∈ Finset.range 3, (i : ℝ) * PC i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
      rw [outsideC3 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 3, (i : ℝ) * PC i) = 1 / 2 from by
    norm_num [Finset.sum_range_succ, PC]] at h2
  exact h2

private theorem hC_mean : statMean PC = 1 / 2 := by
  simp only [statMean]
  exact hC_hasMean.tsum_eq

private theorem hC_Mean : Summable (fun n : ℕ => (n : ℝ) * PC n) :=
  hC_hasMean.summable

private theorem hC_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PC n) (3 / 4) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PC n)
      (∑ i ∈ Finset.range 3, (i : ℝ) ^ 2 * PC i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
      rw [outsideC3 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 3, (i : ℝ) ^ 2 * PC i) = 3 / 4 from by
    norm_num [Finset.sum_range_succ, PC]] at h2
  exact h2

private theorem hC_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PC n) :=
  hC_hasSecond.summable

private theorem hC_var : statVariance PC = 1 / 2 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 1 / 2) ^ 2 * PC n)) (1 / 2) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 1 / 2) ^ 2 * PC n))
        (∑ i ∈ Finset.range 3, (((i : ℝ) - 1 / 2) ^ 2 * PC i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
        rw [outsideC3 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 3, (((i : ℝ) - 1 / 2) ^ 2 * PC i)) = 1 / 2 from by
      norm_num [Finset.sum_range_succ, PC]] at h2
    exact h2
  simp only [statVariance, hC_mean]
  exact h.tsum_eq

private theorem hC_vmr : vmr PC = 1 := by
  simp only [vmr, hC_mean, hC_var]
  norm_num

private theorem hC_nonneg : ∀ n, 0 ≤ PC n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PC]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PC]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PC]
      · simp [PC, hn0, hn1, hn2]

private theorem hC_bal : ∀ n, PC (n + 1)
    = PC n * relGrowth fC gC (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PC, fC, gC, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PC, fC, gC, relGrowth]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PC, fC, gC, relGrowth]
      · have e1 : PC (n + 1) = 0 := by
          have c0 : n + 1 ≠ 0 := by omega
          have c1 : n + 1 ≠ 1 := by omega
          have c2 : n + 1 ≠ 2 := by omega
          simp only [PC, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2]
        have e2 : PC n = 0 := by simp [PC, hn0, hn1, hn2]
        rw [e1, e2]
        simp

private theorem hC_g : ∀ n, 0 < gC (n + 1) := fun n => by norm_num [gC]

private theorem hC_f : ∀ n, 0 ≤ fC (n + 1) := by
  intro n
  by_cases h1 : n + 1 = 1
  · have e : fC (n + 1) = 2 / 5 := by simp only [fC, ite_eq_left h1]
    rw [e]
    norm_num
  · by_cases h2 : n + 1 = 2
    · have e : fC (n + 1) = 1 := by
        simp only [fC, ite_eq_right h1, ite_eq_left h2]
      rw [e]
      norm_num
    · simp only [fC, ite_eq_right h1, ite_eq_right h2, le_refl]

private theorem hC_f1 : 0 < fC 1 := by norm_num [fC]

private theorem hC_thm :
    ((∀ n, relGrowth fC gC (n + 1) ≤ relGrowth fC gC (n + 2)) → 1 ≤ vmr PC) ∧
    ((∀ n, relGrowth fC gC (n + 2) ≤ relGrowth fC gC (n + 1)) → vmr PC ≤ 1) ∧
    ((∀ n, relGrowth fC gC (n + 1) ≤ relGrowth fC gC (n + 2)) →
      (vmr PC = 1 ↔ ∃ c, ∀ n, relGrowth fC gC (n + 1) = c)) ∧
    ((∀ n, relGrowth fC gC (n + 2) ≤ relGrowth fC gC (n + 1)) →
      (vmr PC = 1 ↔ ∃ c, ∀ n, relGrowth fC gC (n + 1) = c)) ∧
    (1 < vmr PC → ∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
    (vmr PC < 1 → ∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)) ∧
    (vmr PC = 1 → (∃ c, ∀ n, relGrowth fC gC (n + 1) = c) ∨
      ((∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
        (∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)))) :=
  vmr_autoregulation fC gC PC hC_g hC_f hC_f1 hC_nonneg hC_sum hC_bal hC_Mean hC_Second

/-- The three-point growth rate is not constant. -/
private theorem hC_notconst : ¬∃ c, ∀ n, relGrowth fC gC (n + 1) = c := by
  intro ⟨c, hc⟩
  have e1 := hc 0
  have e2 := hc 1
  norm_num [relGrowth, fC, gC] at e1 e2
  linarith [e1, e2]

/-- The three-point instance has unit variance-to-mean ratio. -/
example : vmr PC = 1 := hC_vmr

/-- The three-point instance exhibits both autoregulation signs. -/
example : (∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
    (∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)) := by
  have d := hC_thm.2.2.2.2.2.2 hC_vmr
  cases d with
  | inl hc => exact absurd hc hC_notconst
  | inr h => exact h

/-- Levels one and two witness the two autoregulation signs directly. -/
example : relGrowth fC gC 1 < relGrowth fC gC 2 ∧
    relGrowth fC gC 3 < relGrowth fC gC 2 := by
  norm_num [relGrowth, fC, gC]

/-- Birth rates for the geometric law: `h n = n / 2`. -/
private noncomputable def fD : ℕ → ℝ := fun n => (n : ℝ) / 2
/-- Unit degradation rates for the geometric law. -/
private noncomputable def gD : ℕ → ℝ := fun _ => 1
/-- Geometric law with parameter `1 / 2`, positive at every count. -/
private noncomputable def PD : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n / 2

private theorem hD_pos (n : ℕ) : 0 < PD n :=
  div_pos (pow_pos (by norm_num) n) (by norm_num)

private theorem hD_weight : Summable (fun n : ℕ => ((n : ℝ) ^ 2 + 1) * PD n) := by
  apply summable_of_sum_range_le (c := 4) (fun n => mul_nonneg (by positivity) (hD_pos n).le)
  intro n
  have h : ∀ k : ℕ, (∑ i ∈ Finset.range k, ((i : ℝ) ^ 2 + 1) * PD i) +
      ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 4) * (1 / 2 : ℝ) ^ k = 4 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have step : ((k : ℝ) ^ 2 + 1) * PD k +
          (((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) + 4) *
            (1 / 2 : ℝ) ^ (k + 1) =
          ((k : ℝ) ^ 2 + 2 * (k : ℝ) + 4) * (1 / 2 : ℝ) ^ k := by
        simp only [PD, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_range_succ, add_assoc, step]
      exact ih
  have ht : 0 ≤ ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by
    positivity
  linarith [h n]

private theorem hD_summable : Summable PD :=
  Summable.of_nonneg_of_le (fun n => (hD_pos n).le)
    (fun n => by nlinarith [sq_nonneg (n : ℝ), (hD_pos n).le]) hD_weight

private theorem hD_Mean : Summable (fun n : ℕ => (n : ℝ) * PD n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (hD_pos n).le)
    _ hD_weight
  intro n
  nlinarith [sq_nonneg ((n : ℝ) - 1 / 2), hD_pos n]

private theorem hD_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PD n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hD_pos n).le)
    (fun n => by nlinarith [hD_pos n]) hD_weight

private theorem hD_step (n : ℕ) : PD (n + 1) = PD n / 2 := by
  simp only [PD, pow_succ]
  ring

private theorem hD_sum : ∑' n, PD n = 1 := by
  have h := hD_summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, PD, pow_zero] at h
  have ht : (∑' n, PD (n + 1)) = (∑' n, PD n) / 2 := by
    simp only [hD_step, tsum_div_const]
  change 1 / 2 + (∑' n, PD (n + 1)) = ∑' n, PD n at h
  rw [ht] at h
  linarith

private theorem hD_mean : statMean PD = 1 := by
  have h := hD_Mean.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] at h
  have ht : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * PD (n + 1)) =
      (statMean PD + 1) / 2 := by
    simp only [hD_step, Nat.cast_add, Nat.cast_one]
    calc
      _ = ∑' n : ℕ, ((n : ℝ) * PD n + PD n) / 2 :=
        tsum_congr (fun n => by ring)
      _ = (statMean PD + 1) / 2 := by
        rw [tsum_div_const, hD_Mean.tsum_add hD_summable, hD_sum]
        rfl
  rw [ht] at h
  change (statMean PD + 1) / 2 = statMean PD at h
  linarith

private theorem hD_second : (∑' n : ℕ, (n : ℝ) ^ 2 * PD n) = 3 := by
  have h := hD_Second.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add] at h
  have ht : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * PD (n + 1)) =
      ((∑' n : ℕ, (n : ℝ) ^ 2 * PD n) + 3) / 2 := by
    simp only [hD_step, Nat.cast_add, Nat.cast_one]
    calc
      _ = ∑' n : ℕ, ((n : ℝ) ^ 2 * PD n + 2 * ((n : ℝ) * PD n) + PD n) / 2 :=
        tsum_congr (fun n => by ring)
      _ = ((∑' n : ℕ, (n : ℝ) ^ 2 * PD n) + 3) / 2 := by
        rw [tsum_div_const, (hD_Second.add (hD_Mean.mul_left 2)).tsum_add hD_summable,
          hD_Second.tsum_add (hD_Mean.mul_left 2), tsum_mul_left, hD_sum]
        change (_ + 2 * statMean PD + 1) / 2 = (_ + 3) / 2
        rw [hD_mean]
        ring
  rw [ht] at h
  linarith

private theorem hD_var : statVariance PD = 2 := by
  change (∑' n : ℕ, ((n : ℝ) - statMean PD) ^ 2 * PD n) = 2
  rw [hD_mean]
  calc
    _ = ∑' n : ℕ, ((n : ℝ) ^ 2 * PD n - 2 * ((n : ℝ) * PD n) + PD n) :=
      tsum_congr (fun n => by ring)
    _ = 2 := by
      rw [(hD_Second.sub (hD_Mean.mul_left 2)).tsum_add hD_summable,
        hD_Second.tsum_sub (hD_Mean.mul_left 2), tsum_mul_left, hD_second, hD_sum]
      change 3 - 2 * statMean PD + 1 = 2
      rw [hD_mean]
      norm_num

private theorem hD_vmr : vmr PD = 2 := by
  simp [vmr, hD_mean, hD_var]

private theorem hD_bal (n : ℕ) : PD (n + 1) =
    PD n * relGrowth fD gD (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hD_step]
  simp only [relGrowth, fD, gD, div_one]
  field_simp

private theorem hD_nondec (n : ℕ) :
    relGrowth fD gD (n + 1) ≤ relGrowth fD gD (n + 2) := by
  simp only [relGrowth, fD, gD, div_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

private theorem hD_notconst : ¬∃ c, ∀ n, relGrowth fD gD (n + 1) = c := by
  intro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  norm_num [relGrowth, fD, gD] at h0 h1
  linarith

private theorem hD_conclusions : 1 ≤ vmr PD ∧
    (vmr PD = 1 ↔ ∃ c, ∀ n, relGrowth fD gD (n + 1) = c) ∧
    (1 < vmr PD → ∃ n, relGrowth fD gD (n + 1) < relGrowth fD gD (n + 2)) := by
  have h := vmr_autoregulation fD gD PD (fun n => by norm_num [gD])
    (fun n => by simp only [fD]; positivity) (by norm_num [fD]) (fun n => (hD_pos n).le)
    hD_sum hD_bal hD_Mean hD_Second
  exact ⟨h.1 hD_nondec, h.2.2.1 hD_nondec, h.2.2.2.2.1⟩

/-- The geometric law has infinite support. -/
example : ∀ n, 0 < PD n := hD_pos
/-- The geometric law has mean one, variance two and variance-to-mean ratio two. -/
example : statMean PD = 1 ∧ statVariance PD = 2 ∧ vmr PD = 2 :=
  ⟨hD_mean, hD_var, hD_vmr⟩
/-- The geometric law satisfies the nondecreasing-growth bound. -/
example : 1 ≤ vmr PD := hD_conclusions.1
/-- Nonconstant nondecreasing growth rules out unit variance-to-mean ratio. -/
example : vmr PD ≠ 1 := mt hD_conclusions.2.1.mp hD_notconst
/-- The nondecreasing bound and equality case imply strict super-Poisson behavior. -/
example : 1 < vmr PD :=
  lt_of_le_of_ne hD_conclusions.1 (Ne.symm (mt hD_conclusions.2.1.mp hD_notconst))
/-- The super-Poisson geometric law has positive autoregulation. -/
example : ∃ n, relGrowth fD gD (n + 1) < relGrowth fD gD (n + 2) :=
  hD_conclusions.2.2 (by rw [hD_vmr]; norm_num)

/-- Constant unit birth rates for the Poisson law. -/
private noncomputable def fE : ℕ → ℝ := fun _ => 1
/-- Constant unit degradation rates for the Poisson law. -/
private noncomputable def gE : ℕ → ℝ := fun _ => 1
/-- Unnormalized weights of the Poisson law with parameter one. -/
private noncomputable def QE : ℕ → ℝ := fun n => 1 / (n.factorial : ℝ)
/-- Poisson law with parameter one, normalized by its reciprocal-factorial sum. -/
private noncomputable def PE : ℕ → ℝ := fun n => QE n / ∑' k, QE k

private theorem hE_Qpos (n : ℕ) : 0 < QE n :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

private theorem hE_Qstep (n : ℕ) : QE (n + 1) = QE n / ((n + 1 : ℕ) : ℝ) := by
  simp only [QE, Nat.factorial_succ, Nat.cast_mul]
  ring

private theorem hE_Qsummable : Summable QE := by
  apply Summable.of_nonneg_of_le (fun n => (hE_Qpos n).le) _ (hD_summable.mul_left 4)
  intro n
  induction n with
  | zero => norm_num [QE, PD]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [QE, PD]
    · have htwo : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
      rw [hE_Qstep, hD_step]
      calc
        _ ≤ QE n / 2 := div_le_div_of_nonneg_left (hE_Qpos n).le (by norm_num) htwo
        _ ≤ 4 * PD n / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by ring

private theorem hE_QMean : Summable (fun n : ℕ => (n : ℝ) * QE n) := by
  apply (summable_nat_add_iff 1).mp
  convert hE_Qsummable using 1
  ext n
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hE_Qstep]
  field_simp

private theorem hE_QSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * QE n) := by
  apply (summable_nat_add_iff 1).mp
  convert hE_QMean.add hE_Qsummable using 1
  ext n
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hE_Qstep]
  simp only [Nat.cast_add, Nat.cast_one] at hn ⊢
  field_simp

private theorem hE_total_pos : 0 < ∑' n, QE n := by
  have h := hE_Qsummable.le_tsum 0 (fun n _ => (hE_Qpos n).le)
  have h0 : QE 0 = 1 := by norm_num [QE]
  rw [h0] at h
  exact zero_lt_one.trans_le h

private theorem hE_pos (n : ℕ) : 0 < PE n := div_pos (hE_Qpos n) hE_total_pos

private theorem hE_sum : ∑' n, PE n = 1 := by
  simp only [PE, tsum_div_const]
  exact div_self hE_total_pos.ne'

private theorem hE_Mean : Summable (fun n : ℕ => (n : ℝ) * PE n) := by
  simpa only [PE, mul_div_assoc] using hE_QMean.div_const (∑' k, QE k)

private theorem hE_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PE n) := by
  simpa only [PE, mul_div_assoc] using hE_QSecond.div_const (∑' k, QE k)

private theorem hE_bal (n : ℕ) : PE (n + 1) =
    PE n * relGrowth fE gE (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  simp only [PE, hE_Qstep, relGrowth, fE, gE, div_one, mul_one]
  ring

private theorem hE_const : ∃ c, ∀ n, relGrowth fE gE (n + 1) = c :=
  ⟨1, fun n => by simp [relGrowth, fE, gE]⟩

private theorem hE_equalities :
    (vmr PE = 1 ↔ ∃ c, ∀ n, relGrowth fE gE (n + 1) = c) ∧
    (vmr PE = 1 ↔ ∃ c, ∀ n, relGrowth fE gE (n + 1) = c) := by
  have h := vmr_autoregulation fE gE PE (fun n => by norm_num [gE])
    (fun n => by norm_num [fE]) (by norm_num [fE]) (fun n => (hE_pos n).le)
    hE_sum hE_bal hE_Mean hE_Second
  exact ⟨h.2.2.1 (fun n => by simp [relGrowth, fE, gE]),
    h.2.2.2.1 (fun n => by simp [relGrowth, fE, gE])⟩

/-- The Poisson law has infinite support. -/
example : ∀ n, 0 < PE n := hE_pos
/-- Constant growth gives unit variance-to-mean ratio through the nondecreasing case. -/
example : vmr PE = 1 := hE_equalities.1.mpr hE_const
/-- Constant growth gives unit variance-to-mean ratio through the nonincreasing case. -/
example : vmr PE = 1 := hE_equalities.2.mpr hE_const

/-- Strict super-Poisson conclusion from a strict increase under nondecreasing growth. -/
private theorem vmr_gt_one_of_nondec (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n))
    (hmono : ∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2))
    (hstrict : ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) :
    1 < vmr P := by
  have h := vmr_autoregulation f g P hg hf hf1 hP_nonneg hP_sum hP_bal hMean hSecond
  have hge := h.1 hmono
  have hne : vmr P ≠ 1 := by
    intro heq
    have hc := (h.2.2.1 hmono).mp heq
    obtain ⟨c, hc⟩ := hc
    obtain ⟨n, hn⟩ := hstrict
    have e2 : relGrowth f g (n + 2) = c := hc (n + 1)
    rw [hc n, e2] at hn
    exact (lt_irrefl c) hn
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- Strict sub-Poisson conclusion from a strict decrease under nonincreasing growth. -/
private theorem vmr_lt_one_of_noninc (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n))
    (hmono : ∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1))
    (hstrict : ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)) :
    vmr P < 1 := by
  have h := vmr_autoregulation f g P hg hf hf1 hP_nonneg hP_sum hP_bal hMean hSecond
  have hle := h.2.1 hmono
  have hne : vmr P ≠ 1 := by
    intro heq
    have hc := (h.2.2.2.1 hmono).mp heq
    obtain ⟨c, hc⟩ := hc
    obtain ⟨n, hn⟩ := hstrict
    have e2 : relGrowth f g (n + 2) = c := hc (n + 1)
    rw [hc n, e2] at hn
    exact (lt_irrefl c) hn
  exact lt_of_le_of_ne hle hne

end DomainsTest.Biology.VarianceMeanAutoregulation
