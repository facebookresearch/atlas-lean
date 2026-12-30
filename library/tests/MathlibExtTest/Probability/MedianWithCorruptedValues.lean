/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MedianWithCorruptedValues
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for medians with corrupted values

* Five values, four clean ones `1/2, 1/2, 1/2, 3/5` and one corrupted value `100`: every median is
  `1/2`, the sample median is `1/2`, the mean is `1021/50`, and the corrupted value can set the
  mean to any value.
* Four values `0, 0, 2, 2`, an even number with ties: the medians are exactly the numbers of
  `[0, 2]`, and the sample median is the upper middle value `2`.
* Four independent values, each outside `[-1/2, 1/2]` with probability `1/10`, and one corrupted
  value that depends on them: some median lies outside `[-1/2, 1/2]` with probability at most
  `exp (-121/200)`.
* Without corrupted values and with each value outside the interval with probability at most
  `1/8`, the sample median lies outside it with probability at most `exp (-9 n / 32)`.

Every hypothesis of the statements is proved.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.MedianOfMeans MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.MedianWithCorruptedValues

namespace MathlibExtTest.Probability.MedianWithCorruptedValues

/-- Five values, the last one corrupted. -/
noncomputable def five : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 3 / 5, 100]

/-- Two of the five values differ from `1/2`. -/
theorem card_five_ne :
    (univ.filter fun k => five k ∉ Set.Icc (1 / 2 : ℝ) (1 / 2)).card = 2 := by
  have : (univ.filter fun k => five k ∉ Set.Icc (1 / 2 : ℝ) (1 / 2)) = {3, 4} := by
    ext k
    fin_cases k <;> norm_num [five]
  rw [this]
  rfl

/-- **Every median of the five values is `1/2`.** -/
theorem median_five {m : ℝ} (hm : IsMedian (valueLaw five) m) : m = 1 / 2 := by
  have h := mem_Icc_of_isMedian hm (by rw [card_five_ne, Fintype.card_fin]; norm_num)
  exact le_antisymm h.2 h.1

/-- **The sample median of the five values is `1/2`.** -/
theorem sampleMedian_five : sampleMedian five = 1 / 2 :=
  median_five (isMedian_sampleMedian (by norm_num) five)

/-- **The mean of the five values is `1021/50`.** -/
theorem sampleMean_five : sampleMean five = 1021 / 50 := by
  rw [sampleMean_eq_sum_div]
  simp only [Fin.sum_univ_five, Fintype.card_fin, five]
  norm_num

/-- The clean values. -/
noncomputable def clean : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 3 / 5]

/-- **One corrupted value sets the mean to any value.** -/
theorem corrupted_sets_mean (x : ℝ) : ∃ z : Fin 1 → ℝ, sampleMean (Sum.elim clean z) = x :=
  (sampleMean_corrupted clean).1 le_rfl x

/-- **Changing one corrupted value of five from `0` to `1` moves the mean by exactly `1/5`.** -/
theorem corrupted_moves_mean :
    sampleMean (Sum.elim clean (fun _ : Fin 1 => (1 : ℝ))) -
      sampleMean (Sum.elim clean (fun _ : Fin 1 => (0 : ℝ))) = 1 / 5 := by
  rw [(sampleMean_corrupted clean).2.2]
  norm_num

/-- Four values with ties: `0, 0, 2, 2`. -/
noncomputable def ties : Fin 4 → ℝ := ![0, 0, 2, 2]

/-- **The medians of `0, 0, 2, 2` are exactly the numbers of `[0, 2]`.** -/
theorem median_ties (m : ℝ) : IsMedian (valueLaw ties) m ↔ m ∈ Set.Icc (0 : ℝ) 2 := by
  constructor
  · intro hm
    refine mem_Icc_of_isMedian hm ?_
    have : (univ.filter fun k => ties k ∉ Set.Icc (0 : ℝ) 2) = ∅ := by
      ext k
      fin_cases k <;> norm_num [ties]
    rw [this, Fintype.card_fin]
    norm_num
  · rintro ⟨h0, h2⟩
    refine isMedian_valueLaw_iff.2 ⟨by norm_num, ?_, ?_⟩
    · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ univ.filter fun k => ties k ≤ m := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rw [mem_filter]
        rcases hk with rfl | rfl <;> exact ⟨mem_univ _, by simpa [ties] using h0⟩
      have := card_le_card hsub
      rw [Fintype.card_fin]
      have h01 : ({0, 1} : Finset (Fin 4)).card = 2 := rfl
      omega
    · have hsub : ({2, 3} : Finset (Fin 4)) ⊆ univ.filter fun k => m ≤ ties k := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rw [mem_filter]
        rcases hk with rfl | rfl <;> exact ⟨mem_univ _, by simpa [ties] using h2⟩
      have := card_le_card hsub
      rw [Fintype.card_fin]
      have h23 : ({2, 3} : Finset (Fin 4)).card = 2 := rfl
      omega

/-- Two of the values `0, 0, 2, 2` are at most `0`. -/
theorem card_ties_le_zero : (univ.filter fun j => ties j ≤ (0 : ℝ)).card = 2 := by
  have : (univ.filter fun j => ties j ≤ (0 : ℝ)) = {0, 1} := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    fin_cases j <;> norm_num [ties]
  rw [this]
  rfl

/-- All of the values `0, 0, 2, 2` are at most `2`. -/
theorem card_ties_le_two : (univ.filter fun j => ties j ≤ (2 : ℝ)).card = 4 := by
  have : (univ.filter fun j => ties j ≤ (2 : ℝ)) = univ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, iff_true]
    fin_cases j <;> norm_num [ties]
  rw [this]
  rfl

/-- **The sample median of `0, 0, 2, 2` is the upper middle value `2`.** -/
theorem sampleMedian_ties : sampleMedian ties = 2 := by
  have hset : {t | t ∈ Set.range ties ∧ 4 < 2 * (univ.filter fun k => ties k ≤ t).card} =
      ({2} : Set ℝ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      have hv : ties k = 0 ∨ ties k = 2 := by
        fin_cases k <;> norm_num [ties]
      rcases hv with hv | hv
      · rw [hv, card_ties_le_zero] at hk
        omega
      · exact hv
    · rintro rfl
      refine ⟨⟨2, rfl⟩, ?_⟩
      rw [card_ties_le_two]
      omega
  change sInf {t | t ∈ Set.range ties ∧ 4 < 2 * (univ.filter fun k => ties k ≤ t).card} = 2
  rw [hset, csInf_singleton]

/-- The probability `1/10`. -/
noncomputable def tenth : I := ⟨1 / 10, by norm_num, by norm_num⟩

/-- The law of four independent coins, each showing `true` with probability `1/10`. -/
noncomputable def coins : Measure (Fin 4 → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false tenth

/-- An independent value: `1` when its coin shows `true`, `0` otherwise. -/
noncomputable def cleanValue (k : Fin 4) (ω : Fin 4 → Bool) : ℝ := bif ω k then 1 else 0

/-- The corrupted value: it depends on the independent values. -/
noncomputable def corruptValue (ω : Fin 4 → Bool) : Fin 1 → ℝ :=
  fun _ => ∑ k, cleanValue k ω + 100

/-- The independent values are measurable. -/
theorem cleanValue_measurable (k : Fin 4) : Measurable (cleanValue k) :=
  (Measurable.of_discrete (f := fun b : Bool => bif b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply k)

/-- The independent values are independent. -/
theorem cleanValue_indep : iIndepFun cleanValue coins :=
  iIndepFun_pi (X := fun _ b => bif b then (1 : ℝ) else 0) fun _ =>
    Measurable.of_discrete.aemeasurable

/-- Each independent value lies outside `[-1/2, 1/2]` with probability `1/10`. -/
theorem cleanValue_out (k : Fin 4) :
    coins.real {ω | cleanValue k ω ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ≤ 1 / 10 := by
  have hset : {ω : Fin 4 → Bool | cleanValue k ω ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)} =
      {ω | ω k = true} := by
    ext ω
    by_cases h : ω k <;> norm_num [cleanValue, h]
  have hmap : coins.map (Function.eval k) = bernoulliMeasure true false tenth := by
    rw [coins, Measure.pi_map_eval]
    simp
  have hpre : {ω : Fin 4 → Bool | ω k = true} = Function.eval k ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp
  rw [hset, measureReal_def, hpre,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _), hmap,
    ← measureReal_def, bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
      rfl (by simp)]
  simp [tenth]

/-- **Four independent values and one corrupted value.** Some median of the five values lies
outside `[-1/2, 1/2]` with probability at most `exp (-121/200)`. -/
theorem noisy_five :
    coins.real {ω | ∃ m, IsMedian (valueLaw (Sum.elim (fun k => cleanValue k ω)
      (corruptValue ω))) m ∧ m ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ≤ Real.exp (-121 / 200) := by
  have h := measureReal_exists_isMedian_notMem_Icc_le cleanValue_indep cleanValue_measurable
    corruptValue cleanValue_out (by norm_num)
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **The amplification bound for the sample median.** For independent measurable values
`Y₁, …, Yₙ`, each outside `[a, b]` with probability at most `1/8`, the sample median lies outside
`[a, b]` with probability at most `exp (-9 n / 32)`: the case without corrupted values. -/
theorem sampleMedian_amplification {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {Y : Fin n → Ω → ℝ} (hind : iIndepFun Y μ) (hY : ∀ k, Measurable (Y k)) {a b : ℝ}
    (hbad : ∀ k, μ.real {ω | Y k ω ∉ Set.Icc a b} ≤ 1 / 8) :
    μ.real {ω | sampleMedian (fun k => Y k ω) ∉ Set.Icc a b} ≤ Real.exp (-9 * n / 32) := by
  have := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, mul_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have h := measureReal_exists_isMedian_notMem_Icc_le (c := 0) hind hY (fun _ => Fin.elim0) hbad
    (by push_cast; linarith)
  have hlaw : ∀ ω, valueLaw (Sum.elim (fun k => Y k ω) (Fin.elim0 : Fin 0 → ℝ)) =
      valueLaw (fun k => Y k ω) := by
    intro ω
    simp [valueLaw, Fintype.sum_sum_type]
  have hexp : Real.exp (-2 * ((n + (0 : ℕ)) / 2 - (0 : ℕ) - n * (1 / 8)) ^ 2 / n) =
      Real.exp (-9 * n / 32) := by
    congr 1
    push_cast
    field_simp
    ring
  rw [hexp] at h
  refine le_trans (measureReal_mono fun ω hω => ?_) h
  exact ⟨_, (hlaw ω).symm ▸ isMedian_sampleMedian hn _, hω⟩

end MathlibExtTest.Probability.MedianWithCorruptedValues
