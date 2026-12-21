/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.MotifRecoveryEnrichment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Domains.Biology.Omics.MotifRecoveryEnrichment
open scoped BigOperators Nat

noncomputable section

namespace DomainsTest.Biology.Omics.MotifRecoveryEnrichment

local notation "TopFraction" => {f : ℝ // 0 < f ∧ f ≤ 1}

private def topTwo : TopFraction := ⟨2 / 3, by constructor <;> norm_num⟩
private def topAll : TopFraction := ⟨1, by norm_num⟩
private def topDefault : TopFraction := ⟨3 / 100, by constructor <;> norm_num⟩

private def rankings (m : Fin 2) : Equiv.Perm (Fin 3) :=
  if m = 0 then Equiv.refl _ else Equiv.swap 0 2

private def query : Finset (Fin 3) := {0}

private theorem cutoff_two : ⌊topTwo.val * ((3 : ℕ) : ℝ)⌋₊ = 2 := by
  apply (Nat.floor_eq_iff (by norm_num [topTwo])).2
  norm_num [topTwo]

private theorem cutoff_full : ⌊topAll.val * ((3 : ℕ) : ℝ)⌋₊ = 3 := by
  norm_num [topAll]

private theorem cutoff_default : ⌊topDefault.val * ((3 : ℕ) : ℝ)⌋₊ = 0 := by
  apply (Nat.floor_eq_iff (by norm_num [topDefault])).2
  norm_num [topDefault]

private abbrev result := recoveryEnrichment rankings query (by decide) topTwo

-- In rank order 1 or 3, the single query gene is recovered at the corresponding point.
-- The two trajectories through x=0,1,2,3 are (0,1,1,1) and (0,0,0,1).
example : (result 0).1 0 = 0 ∧ (result 0).1 1 = 1 ∧ (result 0).1 2 = 1 ∧ (result 0).1 3 = 1 := by
  simp only [recoveryEnrichment_rec_eq_sum_indicator]
  decide +kernel

example : (result 1).1 0 = 0 ∧ (result 1).1 1 = 0 ∧ (result 1).1 2 = 0 ∧ (result 1).1 3 = 1 := by
  simp only [recoveryEnrichment_rec_eq_sum_indicator]
  decide +kernel

private theorem auc_first : (result 0).2.1 = 2 := by
  rw [recoveryEnrichment_auc_eq_sum, cutoff_two]
  decide +kernel

private theorem auc_second : (result 1).2.1 = 0 := by
  rw [recoveryEnrichment_auc_eq_sum, cutoff_two]
  decide +kernel

-- AUC reaches the upper bound for the first motif; for the second motif it is zero.
example : (result 0).2.1 = 2 * query.card ∧ (result 1).2.1 = 0 := by
  rw [auc_first, auc_second]
  decide +kernel

-- The full cutoff includes a hit that occurs at the very last rank.
example : (recoveryEnrichment rankings query (by decide) topAll 1).2.1 = 1 := by
  rw [recoveryEnrichment_auc_eq_sum, cutoff_full]
  decide +kernel

private theorem expect_pair (v : Fin 2 → ℝ) : (𝔼 j, v j) = (v 0 + v 1) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

-- The two AUCs have mean 1 and population standard deviation 1.
private theorem score_first : (result 0).2.2.1 = some 1 := by
  apply (recoveryEnrichment_nes_eq_some_iff _ _ _ _ _ _).2
  norm_num [expect_pair, auc_first, auc_second]

private theorem score_second : (result 1).2.2.1 = some (-1) := by
  apply (recoveryEnrichment_nes_eq_some_iff _ _ _ _ _ _).2
  norm_num [expect_pair, auc_first, auc_second]

example : (result 0).2.2.1 = some 1 ∧ (result 1).2.2.1 = some (-1) := ⟨score_first, score_second⟩

-- Identical rankings have zero variance even though their AUCs are positive.
private def identical (_ : Fin 2) : Equiv.Perm (Fin 3) := Equiv.refl _

example : (recoveryEnrichment identical query (by decide) topTwo 0).2.1 = 2 ∧
    (recoveryEnrichment identical query (by decide) topTwo 0).2.2.1 = none := by
  constructor
  · rw [recoveryEnrichment_auc_eq_sum, cutoff_two]
    decide +kernel
  · apply (recoveryEnrichment_nes_eq_none_iff _ _ _ _ _).2
    intro j
    simp [recoveryEnrichment_auc_eq_sum, identical]

-- At the omitted 3% fraction on three genes, the cutoff is zero and both AUCs vanish.
example : (recoveryEnrichment rankings query (by decide)) 0 |>.2.2.1 = none := by
  change (recoveryEnrichment rankings query (by decide) topDefault 0).2.2.1 = none
  apply (recoveryEnrichment_nes_eq_none_iff _ _ _ _ _).2
  intro j
  simp only [recoveryEnrichment_auc_eq_sum]
  rw [cutoff_default]
  simp

example : (recoveryEnrichment rankings ∅ (by decide) topTwo 0).2.2.1 = none := by
  apply (recoveryEnrichment_nes_eq_none_iff _ _ _ _ _).2
  intro j
  simp [recoveryEnrichment_auc_eq_sum]

private def tenRankings (m : Fin 10) : Equiv.Perm (Fin 3) :=
  if m = 0 then Equiv.refl _ else Equiv.swap 0 2

private abbrev tenResult := recoveryEnrichment tenRankings query (by decide) topTwo

-- An AUC vector (2,0,…,0) of length 10 has mean 1/5 and standard deviation 3/5.
-- The first score is exactly 3, so this checks the inclusive reporting cutoff.
private theorem threshold_score : (tenResult 0).2.2.1 = some 3 := by
  apply (recoveryEnrichment_nes_eq_some_iff _ _ _ _ _ _).2
  let v (j : Fin 10) : ℝ := ((tenResult j).2.1 : ℝ)
  change 0 < Real.sqrt (𝔼 j, (v j - (𝔼 k, v k)) ^ 2) ∧
    v 0 - (𝔼 k, v k) = 3 * Real.sqrt (𝔼 j, (v j - (𝔼 k, v k)) ^ 2)
  have hzero : v 0 = 2 := by
    have h : (tenResult 0).2.1 = 2 := by
      rw [recoveryEnrichment_auc_eq_sum, cutoff_two]
      decide +kernel
    simp [v, h]
  have hsucc (j : Fin 9) : v j.succ = 0 := by
    have h : (tenResult j.succ).2.1 = 0 := by
      rw [recoveryEnrichment_auc_eq_sum, cutoff_two]
      simp [query, tenRankings, Fin.succ_ne_zero]
    simp [v, h]
  have hmean : (𝔼 j, v j) = 1 / 5 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
    norm_num [hzero, hsucc]
  have hvar : (𝔼 j, (v j - (𝔼 k, v k)) ^ 2) = (3 / 5 : ℝ) ^ 2 := by
    rw [hmean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
    norm_num [hzero, hsucc]
  rw [hzero, hvar, hmean, Real.sqrt_sq (by norm_num : 0 ≤ (3 / 5 : ℝ))]
  norm_num

example : (tenResult 0).2.2.2 = true :=
  (recoveryEnrichment_report_iff _ _ _ _ _).2 ⟨3, threshold_score, le_rfl⟩

-- Client: changing the AUCs (2,0) to (7,3) gives mean 5 and standard deviation 2.
example : (result 0).2.2.1 = some ((7 - 5) / 2 : ℝ) := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := recoveryEnrichment_nes_affine rankings query (by decide) topTwo 0
    (scale := 2) (by norm_num) 3
  norm_num [expect_pair, auc_first, auc_second, hs] at h ⊢
  exact h

end DomainsTest.Biology.Omics.MotifRecoveryEnrichment
