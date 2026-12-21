/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.MarkovPropertyLogRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open Filter Set
open scoped Topology
open MathlibExt.Probability.Statistics.MarkovPropertyLogRank

namespace MathlibExtTest.Probability.Statistics.MarkovPropertyLogRank

/-! ### Step paths

A path that is in state `x` before time `c` and in state `y ≠ x` from `c` on. -/

/-- The path in state `x` before time `c` and in state `y` from `c` on. -/
noncomputable def step (c : ℝ) (x y : ℕ) : ℝ → ℕ := fun t => if t < c then x else y

/-- Just before `t`, a step path is still in its first state exactly when `t ≤ c`. -/
theorem eventually_step_eq_left {c t : ℝ} {x y : ℕ} (hxy : x ≠ y) :
    (∀ᶠ u in 𝓝[<] t, step c x y u = x) ↔ t ≤ c := by
  constructor
  · intro h
    by_contra hct
    have h2 : ∀ᶠ u in 𝓝[<] t, c < u :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT (not_le.1 hct)) fun u hu => hu.1
    obtain ⟨u, hu, hcu⟩ := (h.and h2).exists
    simp only [step, not_lt.2 hcu.le, ite_false] at hu
    exact hxy hu.symm
  · intro htc
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [step, lt_of_lt_of_le (show u < t from hu) htc]

/-- Just before `t`, a step path is in its second state exactly when `c < t`. -/
theorem eventually_step_eq_right {c t : ℝ} {x y : ℕ} (hxy : x ≠ y) :
    (∀ᶠ u in 𝓝[<] t, step c x y u = y) ↔ c < t := by
  constructor
  · intro h
    by_contra htc
    have h2 : ∀ᶠ u in 𝓝[<] t, step c x y u = x :=
      (eventually_step_eq_left hxy).2 (not_lt.1 htc)
    obtain ⟨u, hu, hu'⟩ := (h.and h2).exists
    exact hxy (hu'.symm.trans hu)
  · intro hct
    filter_upwards [Ioo_mem_nhdsLT hct] with u hu
    simp [step, not_lt.2 hu.1.le]

/-! ### A two-subject sample

Subject `0` is in state `0` until time `1` and then in state `1`; subject `1` is in state `1` until
time `1/2` and then in state `0`. Both are under observation up to time `5`. From `s = 0` with
`j = 0`, subject `0` is in the group and subject `1` is not. The only `0 → 1` transition is that of
subject `0` at time `1`, when both subjects are at risk in state `0`; so
`U = 1 - 1/2 = 1/2`, the variance estimate is `1 · 1 / 2² = 1/4`, and `Ū = 1`. -/

/-- The two-subject sample. -/
noncomputable def sample : Sample 2 ℕ where
  path i := if i = 0 then step 1 0 1 else step (1 / 2) 1 0
  censoring _ := 5

theorem stateBefore_zero {t : ℝ} : sample.StateBefore 0 t 0 ↔ t ≤ 1 :=
  eventually_step_eq_left (by decide)

theorem stateBefore_one {t : ℝ} : sample.StateBefore 1 t 0 ↔ 1 / 2 < t :=
  eventually_step_eq_right (by decide)

theorem transitionTimes_zero : sample.transitionTimes 0 1 0 = {1} := by
  ext t
  have hp : sample.path 0 t = if t < 1 then 0 else 1 := rfl
  simp only [Sample.transitionTimes, mem_ofPred_eq, mem_singleton_iff, stateBefore_zero, hp]
  constructor
  · rintro ⟨-, h1, h2, -⟩
    by_cases h : t < 1
    · simp [h] at h2
    · exact le_antisymm h1 (not_lt.1 h)
  · rintro rfl
    norm_num [sample]

theorem transitionTimes_one : sample.transitionTimes 0 1 1 = ∅ := by
  ext t
  have hp : sample.path 1 t = if t < 1 / 2 then 1 else 0 := rfl
  simp only [Sample.transitionTimes, mem_ofPred_eq, mem_empty_iff_false, iff_false,
    stateBefore_one, hp]
  rintro ⟨-, h1, h2, -⟩
  split_ifs at h2 with h
  linarith

theorem allTransitionTimes_eq : sample.allTransitionTimes 0 1 = {1} := by
  ext t
  simp only [Sample.allTransitionTimes, mem_iUnion, Fin.exists_fin_two, transitionTimes_zero,
    transitionTimes_one, mem_singleton_iff, mem_empty_iff_false, or_false]

theorem isAtRisk_one (i : Fin 2) : sample.IsAtRisk 0 i 1 := by
  unfold Sample.IsAtRisk
  refine ⟨?_, by norm_num [sample]⟩
  fin_cases i
  · exact stateBefore_zero.2 le_rfl
  · exact stateBefore_one.2 (by norm_num)

theorem riskCount_one : sample.riskCount 0 1 = 2 := by
  classical
  unfold Sample.riskCount
  rw [Finset.filter_true_of_mem fun i _ => isAtRisk_one i]
  simp

theorem path_zero_zero : sample.path 0 0 = 0 := by
  simp [sample, step]

theorem path_one_zero : sample.path 1 0 = 1 := by
  norm_num [sample, step]

theorem groupRiskCount_one : sample.groupRiskCount 0 0 0 1 = 1 := by
  classical
  unfold Sample.groupRiskCount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp [path_zero_zero, path_one_zero, isAtRisk_one]

theorem transitionCount_one : sample.transitionCount 0 1 1 = 1 := by
  classical
  unfold Sample.transitionCount
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp [transitionTimes_zero, transitionTimes_one]

/-- The log-rank statistic of the example is `1 - 1/2 = 1/2`. -/
theorem logRankStatistic_sample : sample.logRankStatistic 0 0 0 1 = 1 / 2 := by
  unfold Sample.logRankStatistic
  rw [Fin.sum_univ_two, transitionTimes_zero, transitionTimes_one, empty_inter,
    finsum_mem_empty, singleton_inter_of_mem (show (1 : ℝ) ∈ Ici 0 by norm_num),
    finsum_mem_singleton, groupRiskCount_one, riskCount_one]
  simp [Sample.groupIndicator, sample, step]
  norm_num

/-- The variance estimate of the example is `1 · 1 / 2² = 1/4`. -/
theorem logRankVariance_sample : sample.logRankVariance 0 0 0 1 = 1 / 4 := by
  unfold Sample.logRankVariance
  rw [allTransitionTimes_eq, singleton_inter_of_mem (show (1 : ℝ) ∈ Ici 0 by norm_num),
    finsum_mem_singleton, groupRiskCount_one, riskCount_one, transitionCount_one]
  unfold MathlibExt.Probability.Statistics.LogRank.tiedLogRankVarianceTerm
  norm_num

/-- The standardized statistic of the example is `1`. -/
theorem standardizedLogRank_sample : sample.standardizedLogRank 0 0 0 1 = 1 := by
  rw [Sample.standardizedLogRank, logRankStatistic_sample, logRankVariance_sample,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Without ties, the covariance estimate at `s' = s` of the example is its variance estimate. -/
example : sample.logRankCovariance 0 0 0 0 1 = 1 / 4 := by
  rw [Sample.logRankCovariance_self _ _ _ _ _ fun t ht => by
      rw [allTransitionTimes_eq] at ht
      rw [ht.1, transitionCount_one],
    logRankVariance_sample]

/-! ### General properties -/

/-- There is no `l → l` transition, so the statistic of a transition from a state to itself is
`0`. -/
example {S : Type*} {n : ℕ} (D : Sample n S) (j l : S) (s : ℝ) :
    D.logRankStatistic j s l l = 0 := by
  unfold Sample.logRankStatistic Sample.transitionTimes
  simp

/-- From a start time after every censoring time, no subject is under observation, so the
statistic vanishes. -/
example {S : Type*} {n : ℕ} (D : Sample n S) (j l m : S) (s : ℝ)
    (hs : ∀ i, D.censoring i < s) : D.logRankStatistic j s l m = 0 :=
  D.logRankStatistic_eq_zero_of_forall_in_group (fun i hi => absurd hi (not_le.2 (hs i))) l m

end MathlibExtTest.Probability.Statistics.MarkovPropertyLogRank
