/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.RareLargeLoss

/-!
# Rare large losses of a bandit policy: examples

* A policy that never plays the arm `a` (`L = 0`): the probability of at most `m` plays is at least
  `1/2`; with a gap, a loss of at least `Δ (n - m)` has probability at least `1/2`, and at most
  `n / 2` plays and a loss of at least `Δ n / 2` have probability at least `1/4`.
* The same bandit twice (`D = 0`): the bound is `exp(-log 2 / (1 - L/m))`.
* A policy that plays the arm `a` in the first round only (`L = 1`, `m = 2`): the bound is
  `exp(-2 (D + log 2))`.
* Gaussian arms with `Δ = δ = σ = 1`: `D = 2`, and for `L = 1`, `m = 2` the bound is `exp(-4) / 4`.
* The price of safety with `D = 0`, `m = 1` and `p = 1/8`: `L ≥ 2/3`.
-/

namespace CSLibExtTest.RareLargeLoss

open Cslib.MachineLearning.Bandit MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

-- The policy that plays the arm `d t` in round `t + 1`, whatever the history.
private noncomputable def timePolicy {k : ℕ} (d : ℕ → Fin k) : Policy k where
  kernel t := Kernel.const _ (Measure.dirac (d t))
  isMarkovKernel_kernel _ := inferInstance

-- Its mean number of plays of the arm `a` is the number of rounds `t < n` with `d t = a`.
private theorem meanPullCount_timePolicy {k : ℕ} (ν : StochasticBandit k) (d : ℕ → Fin k)
    (n : ℕ) (a : Fin k) :
    meanPullCount ν (timePolicy d) n a = ∑ t : Fin n, if d t = a then (1 : ℝ) else 0 := by
  have h2 := (klDiv_canonicalLaw_eq_sum ν ν (timePolicy d) n).2 a
  have hround : ∀ t : Fin n, canonicalLaw ν (timePolicy d) n {h | (h t).1 = a} =
      if d t = a then 1 else 0 := by
    intro t
    have hm := map_take_action_canonicalLaw (ν := ν) (π := timePolicy d) t
    have hmeas : Measurable (fun h : History k n ↦ (Fin.take t t.isLt.le h, (h t).1)) :=
      (History.measurable_take_action t)
    have : canonicalLaw ν (timePolicy d) n {h | (h t).1 = a} =
        ((canonicalLaw ν (timePolicy d) n).map
          (fun h ↦ (Fin.take t t.isLt.le h, (h t).1))) (Set.univ ×ˢ {a}) := by
      rw [Measure.map_apply hmeas (MeasurableSet.univ.prod (measurableSet_singleton a))]
      congr 1
      ext h; simp
    rw [this, hm]
    simp only [timePolicy, Measure.compProd_const, Measure.prod_prod, measure_univ, one_mul,
      Measure.dirac_apply' _ (measurableSet_singleton a), Set.indicator, Set.mem_singleton_iff,
      Pi.one_apply]
  rw [meanPullCount, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun h ↦ Nat.cast_nonneg _)
    ((measurable_from_nat.comp (measurable_pullCount a)).aestronglyMeasurable)]
  simp only [ENNReal.ofReal_natCast]
  rw [← h2]
  simp only [hround]
  rw [ENNReal.toReal_sum (fun t _ ↦ by split_ifs <;> simp)]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

-- A policy that never plays the arm `1`: `L = 0`, and the probability of at most `m > 0` plays of
-- the arm `1` in `ν` is at least `1/2`.
example (ν ν' : StochasticBandit 2) (n : ℕ) (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j)
    (hD : klDiv (ν'.law 1) (ν.law 1) ≠ ∞) {m : ℝ} (hm : 0 < m) :
    1 / 2 ≤ (canonicalLaw ν (timePolicy fun _ ↦ 0) n).real {h | (pullCount 1 h : ℝ) ≤ m} := by
  have hL : meanPullCount ν' (timePolicy fun _ ↦ (0 : Fin 2)) n 1 = 0 := by
    rw [meanPullCount_timePolicy]; simp
  have h := exp_le_measureReal_pullCount_le ν ν' _ n 1 hdiff hD (m := m) (by rw [hL]; exact hm)
  rw [hL, zero_mul, zero_add, zero_div, sub_zero, div_one, Real.exp_neg,
    Real.exp_log (by norm_num)] at h
  linarith

-- The same policy with the arm `1` best by a gap `Δ`: a loss of at least `Δ n / 2` has probability
-- at least `1/4`.
example (ν ν' : StochasticBandit 2) (n : ℕ) (hn : 1 ≤ n) (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j)
    (hD : klDiv (ν'.law 1) (ν.law 1) ≠ ∞) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgap : ∀ j, j ≠ 1 → ν.mean j + Δ ≤ ν.mean 1) :
    1 / 4 ≤ (canonicalLaw ν (timePolicy fun _ ↦ 0) n).real
      {h | Δ * n / 2 ≤ Cslib.MachineLearning.SimpleRegret.cumulativeRegret ν h} := by
  have hL : meanPullCount ν' (timePolicy fun _ ↦ (0 : Fin 2)) n 1 = 0 := by
    rw [meanPullCount_timePolicy]; simp
  have h := ((large_loss ν ν' _ n 1 hdiff hD hΔ hgap).2 0 hn (by rw [hL]; simp)
    (by rw [hL]; simp)).2
  simpa using h

-- The same policy: the loss is at least `Δ (n - m)` with probability at least `1/2`, and at most
-- `n / 2` plays of the arm `1` have probability at least `1/4`.
example (ν ν' : StochasticBandit 2) (n : ℕ) (hn : 1 ≤ n) (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j)
    (hD : klDiv (ν'.law 1) (ν.law 1) ≠ ∞) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hgap : ∀ j, j ≠ 1 → ν.mean j + Δ ≤ ν.mean 1) {m : ℝ} (hm : 0 < m) :
    1 / 2 ≤ (canonicalLaw ν (timePolicy fun _ ↦ 0) n).real
        {h | Δ * (n - m) ≤ Cslib.MachineLearning.SimpleRegret.cumulativeRegret ν h} ∧
      1 / 4 ≤ (canonicalLaw ν (timePolicy fun _ ↦ 0) n).real
        {h | (pullCount 1 h : ℝ) ≤ n / 2} := by
  have hL : meanPullCount ν' (timePolicy fun _ ↦ (0 : Fin 2)) n 1 = 0 := by
    rw [meanPullCount_timePolicy]; simp
  have h := large_loss ν ν' (timePolicy fun _ ↦ 0) n 1 hdiff hD hΔ hgap
  constructor
  · have h1 := h.1 m (by rw [hL]; exact hm)
    rw [hL, zero_mul, zero_add, zero_div, sub_zero, div_one, Real.exp_neg,
      Real.exp_log (by norm_num)] at h1
    linarith
  · simpa using (h.2 0 hn (by rw [hL]; simp) (by rw [hL]; simp)).1

-- The same bandit twice (`D = 0`): the bound is `exp(-log 2 / (1 - L/m))`.
example (ν : StochasticBandit 2) (π : Policy 2) (n : ℕ) {m : ℝ}
    (hm : meanPullCount ν π n 1 < m) :
    Real.exp (-(Real.log 2 / (1 - meanPullCount ν π n 1 / m))) ≤
      (canonicalLaw ν π n).real {h | (pullCount 1 h : ℝ) ≤ m} := by
  have h := exp_le_measureReal_pullCount_le ν ν π n 1 (fun _ _ ↦ rfl) (by simp) hm
  simpa using h

-- A policy that plays the arm `1` in the first round only: `L = 1`, and for `m = 2` the bound is
-- `exp(-2 (D + log 2))`.
example (ν ν' : StochasticBandit 2) (n : ℕ) (hn : 1 ≤ n) (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j)
    (hD : klDiv (ν'.law 1) (ν.law 1) ≠ ∞) :
    Real.exp (-(2 * ((klDiv (ν'.law 1) (ν.law 1)).toReal + Real.log 2))) ≤
      (canonicalLaw ν (timePolicy fun t ↦ if t = 0 then 1 else 0) n).real
        {h | (pullCount 1 h : ℝ) ≤ 2} := by
  have hL : meanPullCount ν' (timePolicy fun t ↦ if t = 0 then (1 : Fin 2) else 0) n 1 = 1 := by
    rw [meanPullCount_timePolicy]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp
  have h := exp_le_measureReal_pullCount_le ν ν' _ n 1 hdiff hD (m := 2)
    (by rw [hL]; norm_num)
  rw [hL] at h
  convert h using 3
  ring

-- Gaussian arms with `Δ = δ = σ = 1`: `D = 2`.
example (ν ν' : StochasticBandit 2) (π : Policy 2) (n : ℕ)
    (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j) (hν : ν.law 1 = gaussianReal (0 + 1) 1)
    (hν' : ν'.law 1 = gaussianReal (0 - 1) 1) :
    klDiv (ν'.law 1) (ν.law 1) = ENNReal.ofReal 2 := by
  have h := (gaussian_rare_loss ν ν' π n 1 hdiff (by norm_num) hν hν'
    (lt_add_one (meanPullCount ν' π n 1))).1
  rw [h]
  norm_num

-- The same Gaussian arms and the policy that plays the arm `1` in the first round only (`L = 1`):
-- at most `2` plays of the arm `1` have probability at least `exp(-4) / 4`.
example (ν ν' : StochasticBandit 2) (n : ℕ) (hn : 1 ≤ n)
    (hdiff : ∀ j, j ≠ 1 → ν.law j = ν'.law j) (hν : ν.law 1 = gaussianReal (0 + 1) 1)
    (hν' : ν'.law 1 = gaussianReal (0 - 1) 1) :
    Real.exp (-4) / 4 ≤ (canonicalLaw ν (timePolicy fun t ↦ if t = 0 then 1 else 0) n).real
      {h | (pullCount 1 h : ℝ) ≤ 2} := by
  have hL : meanPullCount ν' (timePolicy fun t ↦ if t = 0 then (1 : Fin 2) else 0) n 1 = 1 := by
    rw [meanPullCount_timePolicy]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp
  have h := (gaussian_rare_loss ν ν' _ n 1 hdiff (by norm_num) hν hν' (m := 2)
    (by rw [hL]; norm_num)).2
  rw [hL] at h
  have he : Real.exp (-((1 * ((1 + 1) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) + Real.log 2) /
      (1 - 1 / 2))) = Real.exp (-4) / 4 := by
    have h4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by norm_num)]; norm_num
    rw [show Real.exp (-4) / 4 = Real.exp (-4) * (Real.exp (2 * Real.log 2))⁻¹ by
      rw [h4, div_eq_mul_inv], ← Real.exp_neg, ← Real.exp_add]
    congr 1
    simp only [NNReal.coe_one]
    ring
  rw [he] at h
  exact h

-- The price of safety with `D = 0`, `m = 1` and `p = 1/8`: at least `2/3` plays in the mean.
example (ν : StochasticBandit 2) (π : Policy 2) (n : ℕ)
    (hP : (canonicalLaw ν π n).real {h | (pullCount 1 h : ℝ) ≤ 1} ≤ 1 / 8) :
    2 / 3 ≤ meanPullCount ν π n 1 := by
  have h := le_meanPullCount_of_measureReal_le ν ν π n 1 (fun _ _ ↦ rfl) (by simp) one_pos
    (by norm_num) (by norm_num) hP
  have h8 : Real.log (1 / (1 / 8)) = 3 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 / 8) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [klDiv_self, ENNReal.toReal_zero, zero_add, div_one, h8] at h
  convert h using 1
  field_simp
  ring

end CSLibExtTest.RareLargeLoss
