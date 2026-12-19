/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LittlesLaw
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sample-path Little's law on dense and sparse arrival paths -/

open Filter MeasureTheory
open scoped BigOperators Topology

private def arrival (i : ℕ) : ℝ := ((i - 1 : ℕ) : ℝ)

private def sojourn (i : ℕ) : ℝ := if i = 0 then 3 else if i = 1 then 0 else 1

private lemma arrival_mono : Monotone arrival :=
  fun _ _ h => Nat.cast_le.mpr (Nat.sub_le_sub_right h 1)

private lemma arrival_tendsto : Tendsto arrival atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge r
  exact eventually_atTop.2 ⟨k + 1, fun i hi => hk.trans (Nat.cast_le.mpr (by omega))⟩

private lemma sojourn_nonneg (i : ℕ) : 0 ≤ sojourn i := by
  unfold sojourn
  split <;> (try split) <;> positivity

private lemma arrival_count {t : ℝ} (ht : 0 ≤ t) :
    {i : ℕ | arrival i ≤ t}.ncard = ⌊t⌋₊ + 2 := by
  have hset : {i : ℕ | arrival i ≤ t} = (Finset.range (⌊t⌋₊ + 2) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, arrival, ← Nat.le_floor_iff ht]
    omega
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

private lemma count_floor_succ_succ_limit :
    Tendsto (fun t : ℝ => ((⌊t⌋₊ + 2 : ℕ) : ℝ) / t) atTop (𝓝 1) := by
  have hTwo : Tendsto (fun t : ℝ => (2 : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_div, add_zero] using
    (tendsto_nat_floor_div_atTop (R := ℝ)).add hTwo

private lemma sojourn_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range n, sojourn i = (n : ℝ) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num [Finset.sum_range_succ, sojourn]
  | succ k ih =>
    change ∑ i ∈ Finset.range (2 + k + 1), sojourn i = ((2 + k + 1 : ℕ) : ℝ) + 1
    rw [Finset.sum_range_succ, ih, Nat.cast_add_one]
    simp [sojourn, show 2 + k ≠ 1 by omega, add_assoc]

private lemma sojourn_average :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, sojourn i) / (n : ℝ)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add hInv
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sojourn_sum n hn, add_div, div_self hn']

-- Both time-zero arrivals are counted, but the second has an empty occupancy interval.
example : {i : ℕ | arrival i ≤ 0}.ncard = 2 ∧
    {i : ℕ | arrival i ≤ 0 ∧ (0 : ℝ) < arrival i + sojourn i} = {0} := by
  refine ⟨by simpa using arrival_count (t := 0) le_rfl, ?_⟩
  ext i
  obtain rfl | hi := Nat.eq_zero_or_pos i
  · norm_num [arrival, sojourn]
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hi.ne', iff_false]
    rintro ⟨ha, hw⟩
    have hai : i - 1 = 0 := Nat.cast_nonpos.mp ha
    have : i = 1 := by omega
    subst i
    norm_num [arrival, sojourn] at hw

-- Even the customer arriving strictly later at time one can depart before customer zero.
example : arrival 0 < arrival 2 ∧ arrival 2 + sojourn 2 < arrival 0 + sojourn 0 := by
  norm_num [arrival, sojourn]

-- Two simultaneous arrivals at zero, a zero sojourn, and no FIFO assumption; rate = mean = 1.
example : Tendsto (fun t : ℝ =>
    (∫ s in (0 : ℝ)..t, ({i : ℕ | arrival i ≤ s ∧ s < arrival i + sojourn i}.ncard : ℝ)) / t)
    atTop (𝓝 1) := by
  have hRate : Tendsto (fun t : ℝ => ({i : ℕ | arrival i ≤ t}.ncard : ℝ) / t) atTop (𝓝 1) := by
    refine count_floor_succ_succ_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [arrival_count ht]
  simpa only [one_mul] using WantedExt.Probability.littlesLaw_samplePath (a := arrival)
    (fun _ => Nat.cast_nonneg _) arrival_mono arrival_tendsto sojourn_nonneg hRate sojourn_average

-- Squared arrival times still give infinitely many arrivals but limiting rate zero and mean one.
example : Tendsto (fun t : ℝ =>
    (∫ s in (0 : ℝ)..t,
      ({i : ℕ | arrival i ^ 2 ≤ s ∧ s < arrival i ^ 2 + sojourn i}.ncard : ℝ)) / t)
    atTop (𝓝 0) := by
  let a (i : ℕ) : ℝ := arrival i ^ 2
  have ha : ∀ i, 0 ≤ a i := fun i => sq_nonneg (arrival i)
  have hmono : Monotone a := fun i _ h => pow_le_pow_left₀ (Nat.cast_nonneg (i - 1)) (arrival_mono h) 2
  have htop : Tendsto a atTop atTop := (tendsto_pow_atTop two_ne_zero).comp arrival_tendsto
  have hN {t : ℝ} (ht : 0 ≤ t) : {i : ℕ | a i ≤ t}.ncard = ⌊Real.sqrt t⌋₊ + 2 := by
    have hset : {i : ℕ | a i ≤ t} = {i : ℕ | arrival i ≤ Real.sqrt t} := by
      ext i
      exact (Real.le_sqrt (Nat.cast_nonneg (i - 1)) ht).symm
    rw [hset, arrival_count (Real.sqrt_nonneg t)]
  have hRate : Tendsto (fun t : ℝ => ({i : ℕ | a i ≤ t}.ncard : ℝ) / t) atTop (𝓝 0) := by
    have h := (count_floor_succ_succ_limit.comp Real.tendsto_sqrt_atTop).mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hN ht.le]
    change ((⌊Real.sqrt t⌋₊ + 2 : ℕ) : ℝ) / Real.sqrt t * (Real.sqrt t)⁻¹ = _ / t
    rw [← div_eq_mul_inv, div_div, ← sq, Real.sq_sqrt ht.le]
  simpa only [zero_mul, a] using WantedExt.Probability.littlesLaw_samplePath
    ha hmono htop sojourn_nonneg hRate sojourn_average
