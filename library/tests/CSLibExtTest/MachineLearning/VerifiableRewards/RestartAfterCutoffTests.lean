/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.RestartAfterCutoff
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for restarting after a cutoff

* An attempt that ends after `1` token or after `100` tokens, each with probability `1/2`: the
  cutoff `1` costs `2` tokens on average, the cutoff `100` (never stopping) costs `50.5`.
* An attempt that ends after `1` token with probability `1/4`, after `3` tokens with probability
  `1/4` and never with probability `1/2`: the cutoffs `1`, `2`, `3` cost `4`, `7`, `5`, and a
  cutoff `L ≥ 3` costs `5 + (L - 3)`.
* A geometric attempt with `q = 1/3`: every cutoff costs `3`.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.RestartAfterCutoffTests

open Finset Cslib.MachineLearning.VerifiableRewards.RestartAfterCutoff

-- `1` or `100` tokens, each with probability `1/2`.
private noncomputable def twoTimes (t : ℕ) : ℝ :=
  (if t = 1 then 1 / 2 else 0) + (if t = 100 then 1 / 2 else 0)

example : truncMean twoTimes 1 / cdf twoTimes 1 = 2 := by
  norm_num [truncMean, cdf, twoTimes]

example : truncMean twoTimes 100 / cdf twoTimes 100 = 101 / 2 := by
  norm_num [truncMean, cdf, twoTimes, sum_add_distrib, mul_add, mul_ite]

-- An attempt that never ends with probability `1/2`.
private noncomputable def withAtom (t : ℕ) : ℝ :=
  (if t = 1 then 1 / 4 else 0) + (if t = 3 then 1 / 4 else 0)

private lemma withAtom_zero : ∀ t, 3 < t → withAtom t = 0 := fun t ht => by
  have h1 : t ≠ 1 := by omega
  have h3 : t ≠ 3 := by omega
  simp [withAtom, h1, h3]

example : truncMean withAtom 1 / cdf withAtom 1 = 4 ∧
    truncMean withAtom 2 / cdf withAtom 2 = 7 ∧ truncMean withAtom 3 / cdf withAtom 3 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [truncMean, cdf, withAtom, sum_add_distrib, mul_add, mul_ite]

example (L : ℕ) (hL : 3 ≤ L) :
    truncMean withAtom L / cdf withAtom L = 5 + ((L : ℝ) - 3) := by
  have hp : ∀ t, 0 ≤ withAtom t := fun t => by unfold withAtom; split_ifs <;> norm_num
  have hF3 : cdf withAtom 3 = 1 / 2 := by
    norm_num [cdf, withAtom, sum_add_distrib]
  have hm3 : truncMean withAtom 3 = 5 / 2 := by
    norm_num [truncMean, cdf, withAtom, sum_add_distrib, mul_add, mul_ite]
  have hmass : ∀ L, cdf withAtom L ≤ 1 := fun L => by
    calc cdf withAtom L ≤ cdf withAtom (max L 3) :=
          sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_left _ _))
            fun t _ _ => hp t
      _ = cdf withAtom 3 := by
          rw [cdf, cdf]
          refine (sum_subset (Icc_subset_Icc le_rfl (le_max_right _ _)) fun t ht ht' => ?_).symm
          apply withAtom_zero
          simp only [mem_Icc, not_and, not_le] at ht ht'
          exact ht' ht.1
      _ ≤ 1 := by rw [hF3]; norm_num
  obtain ⟨h1, h2⟩ := (restart_cost (fun t _ => hp t) hmass).2.2.2 3 withAtom_zero L hL
  rw [h1, h2, hF3, hm3]
  field_simp
  ring

-- Geometric with `q = 1/3`: every cutoff costs `3`.
example (L : ℕ) (hL : 1 ≤ L) :
    truncMean (fun t => 1 / 3 * (1 - 1 / 3) ^ (t - 1)) L /
      cdf (fun t => 1 / 3 * (1 - 1 / 3) ^ (t - 1)) L = 3 := by
  rw [(geometric_no_restart_gain (q := 1 / 3) (by norm_num) (by norm_num)).2.1 L hL]
  norm_num

end Cslib.MachineLearning.VerifiableRewards.RestartAfterCutoffTests
