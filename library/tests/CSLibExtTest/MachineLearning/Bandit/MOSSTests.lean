/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.MOSS
import CSLibExt.MachineLearning.Bandit.GaussianMinimaxLowerBound
import CSLibExtTest.MachineLearning.ETC.ConcentrationTests

/-!
# Tests for `CSLibExt.MachineLearning.Bandit.MOSS`

* The bonus vanishes once `k s ≥ n`, and `mossBonus 1 4 1 = √(4 log 4)`.
* With `k = n = 2`, MOSS plays arm `0` and then arm `1`, whatever the first reward, and the bonus
  after one or two plays is `0`.
* With `k = n = 2` and the deterministic rewards `16` for arm `0` and `0` for arm `1` (means `16`
  and `0`, gap `16`): the index of arm `0` after one or two plays is `16`, so its largest drop
  below its mean is `D = 0`; arm `1` is played `T = 1` time; and the number `κ` of sample sizes
  `s ∈ {1, 2}` at which the index of arm `1` reaches its mean plus half its gap, `8`, is `0`. So
  `T ≤ κ` fails for an arm whose gap exceeds `2 D`, while `T ≤ 1 + κ` holds.
* For Gaussian arms with variance `1` and means in `[0, 1]`, and `n ≥ k - 1 ≥ 1`, the regret of
  MOSS is at most `40 √(k n)`, while every policy has regret at least `√((k - 1) n) / 27` on one
  of these bandits (`exists_sqrt_div_le_regret_gaussianReal`).
-/

namespace CSLibExtTest.MachineLearning.Bandit.MOSS

open MeasureTheory ProbabilityTheory Finset Real
open Cslib.MachineLearning Cslib.MachineLearning.Bandit

/-! ### The bonus -/

example {k n s : ℕ} (h : n ≤ k * s) : mossBonus k n s = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [mossBonus]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [mossBonus]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (n : ℝ) / (k * s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast h
  rw [mossBonus, (posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (by positivity)]; exact h1)]
  simp

example : mossBonus 1 4 1 = √(4 * log 4) := by
  simp [mossBonus, posLog_eq_log (show (1 : ℝ) ≤ |4| by norm_num)]

/-! ### Two arms and two rounds -/

example : mossBonus 2 2 1 = 0 ∧ mossBonus 2 2 2 = 0 := by
  constructor
  · simp [mossBonus]
  · have : posLog ((2 : ℝ)⁻¹) = 0 := (posLog_eq_zero_iff _).2 (by norm_num [abs_of_nonneg])
    simp [mossBonus, this]

-- After the empty history all the arms have index `+∞`, and MOSS plays the least arm.
private theorem mossArm_default : mossArm 2 (default : History 2 0) = 0 := by
  have h : (List.finRange 2).argmax (mossIndex 2 (default : History 2 0)) = some 0 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 0, fun a _ ↦ ?_, fun a _ _ ↦ ?_⟩
    · simp [mossIndex, pullCount]
    · rw [List.idxOf_finRange, List.idxOf_finRange, Fin.val_zero]
      exact Nat.zero_le _
  rw [mossArm, h, Option.getD_some]

-- After one round in which arm `0` is played with any reward `r`, MOSS plays arm `1`.
private theorem mossArm_one (r : ℝ) : mossArm 2 (fun _ ↦ ((0 : Fin 2), r) : History 2 1) = 1 := by
  have hc : pullCount 1 (fun _ ↦ ((0 : Fin 2), r) : History 2 1) = 0 := by simp [pullCount]
  have hc0 : pullCount 0 (fun _ ↦ ((0 : Fin 2), r) : History 2 1) = 1 := by simp [pullCount]
  have h : (List.finRange 2).argmax (mossIndex 2 (fun _ ↦ ((0 : Fin 2), r) : History 2 1)) =
      some 1 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 1, fun a _ ↦ ?_, fun a _ ha ↦ ?_⟩
    · simp [mossIndex, hc]
    · fin_cases a
      · simp [mossIndex, hc, hc0] at ha
      · exact le_rfl
  rw [mossArm, h, Option.getD_some]

/-! ### Deterministic rewards `16` and `0` -/

-- The bonus after one or two plays for `k = n = 2`.
private theorem mossBonus_two_two {s : ℕ} (hs : s ∈ Icc 1 2) : mossBonus 2 2 s = 0 := by
  rcases (mem_Icc.1 hs) with ⟨h1, h2⟩
  interval_cases s
  · simp [mossBonus]
  · have : posLog ((2 : ℝ)⁻¹) = 0 := (posLog_eq_zero_iff _).2 (by norm_num [abs_of_nonneg])
    simp [mossBonus, this]

-- The reward stacks: every entry of arm `0` is `16` and every entry of arm `1` is `0`.
private def detStacks : ℕ → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 16 else 0

-- The mean of the first `s ≥ 1` entries of a constant stack is the constant.
private theorem empMean_const {c : ℝ} {s : ℕ} (hs : 1 ≤ s) :
    UCB.empMean (fun _ ↦ c) s = c := by
  have : (s : ℝ) ≠ 0 := by positivity
  simp [UCB.empMean, this]

-- The bandit with these deterministic rewards: means `16` and `0`, gap `16`.
private noncomputable def diracBandit : StochasticBandit 2 :=
  ⟨fun i ↦ Measure.dirac (if i = 0 then 16 else 0), fun _ ↦ inferInstance⟩

example : diracBandit.mean 0 = 16 ∧ diracBandit.mean 1 = 0 ∧
    diracBandit.maxMean - diracBandit.mean 1 = 16 := by
  have h0 : diracBandit.mean 0 = 16 := by simp [StochasticBandit.mean, diracBandit]
  have h1 : diracBandit.mean 1 = 0 := by simp [StochasticBandit.mean, diracBandit]
  have hmax : diracBandit.maxMean = 16 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (h0 ▸ diracBandit.mean_le_maxMean 0)
    fin_cases i
    · exact h0.le
    · simp [h1]
  exact ⟨h0, h1, by rw [hmax, h1]; norm_num⟩

-- `D = 0`: the index of arm `0` after `s ∈ {1, 2}` plays equals its mean `16`.
example : ∀ s ∈ Icc 1 2,
    16 - (UCB.empMean (fun m ↦ detStacks m 0) s + mossBonus 2 2 s) = 0 := fun s hs ↦ by
  simp [detStacks, empMean_const (mem_Icc.1 hs).1, mossBonus_two_two hs]

-- `κ = 0`: the index of arm `1` after `s ∈ {1, 2}` plays is `0 < 0 + 16 / 2`.
example : #{s ∈ Icc 1 2 | (0 : ℝ) + 16 / 2 ≤
    UCB.empMean (fun m ↦ detStacks m 1) s + mossBonus 2 2 s} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs
  simp [detStacks, empMean_const (mem_Icc.1 hs).1, mossBonus_two_two hs]

-- `T = 1`: on these detStacks MOSS plays arm `0` and then arm `1`.
example : pullCount 1 (detRun (fun _ h ↦ mossArm 2 h) detStacks 2) = 1 := by
  have h1 : detRun (fun _ h ↦ mossArm 2 h) detStacks 1 = fun _ ↦ ((0 : Fin 2), (16 : ℝ)) := by
    have h0 : detRun (fun _ h ↦ mossArm 2 h) detStacks 0 = (default : History 2 0) :=
      Subsingleton.elim _ _
    rw [detRun_succ, h0, mossArm_default]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [detStacks, Fin.snoc]
  rw [detRun_succ, pullCount_snoc, h1, mossArm_one]
  simp [pullCount]

/-! ### Gaussian arms and the minimax order -/

section Gaussian

variable {k : ℕ}

-- For Gaussian arms with variance `1` and means in `[0, 1]`, `k ≥ 2` and `n ≥ k - 1`: every policy
-- has regret at least `√((k - 1) n) / 27` on one of these bandits, and MOSS has regret at most
-- `40 √(k n)` on all of them.
example [NeZero k] (hk : 2 ≤ k) {n : ℕ} (hn : k - 1 ≤ n) :
    (∀ p : Policy k, ∃ μ : Fin k → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ ν : StochasticBandit k, (∀ i, ν.law i = gaussianReal (μ i) 1) →
        √(((k : ℝ) - 1) * n) / 27 ≤ regret ν p n) ∧
    ∀ μ : Fin k → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ ν : StochasticBandit k, (∀ i, ν.law i = gaussianReal (μ i) 1) →
        regret ν (moss n) n ≤ 40 * √(k * n) := by
  refine ⟨fun p ↦ exists_sqrt_div_le_regret_gaussianReal hk hn p, fun μ hμ ν hν ↦ ?_⟩
  have hmean : ∀ i, ν.mean i = μ i := fun i ↦ by
    rw [StochasticBandit.mean, hν i]
    exact integral_id_gaussianReal
  have hsub : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i) := fun i ↦ by
    rw [hmean, hν i]
    exact CSLibExtTest.MachineLearning.ETC.Concentration.hasSubgaussianMGF_gaussianReal_sub (μ i)
  refine (regret_moss_le hsub n).trans ?_
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hΔ1 : ∀ i, ν.maxMean - ν.mean i ≤ 1 := fun i ↦ by
    rw [← ha, hmean, hmean]
    linarith [(hμ a).2, (hμ i).1]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsum : ∑ i, (ν.maxMean - ν.mean i) ≤ (k : ℝ) - 1 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ a), ha, sub_self, zero_add]
    calc ∑ i ∈ univ.erase a, (ν.maxMean - ν.mean i) ≤ ∑ _i ∈ univ.erase a, (1 : ℝ) :=
          sum_le_sum fun i _ ↦ hΔ1 i
      _ = (k : ℝ) - 1 := by
          rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (k : ℝ) - 1 ≤ n := by
    have : ((k - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hkn : (k : ℝ) - 1 ≤ √(k * n) := by
    calc (k : ℝ) - 1 = √(((k : ℝ) - 1) ^ 2) := (sqrt_sq (by linarith)).symm
      _ ≤ √(k * n) := sqrt_le_sqrt (by nlinarith)
  linarith

end Gaussian

end CSLibExtTest.MachineLearning.Bandit.MOSS
