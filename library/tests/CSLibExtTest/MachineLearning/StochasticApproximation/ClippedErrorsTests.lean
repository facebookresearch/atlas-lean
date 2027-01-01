/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.ClippedErrors

/-!
# Clipped errors hide rare large rewards: tests

With `κ = 1` and `γ = 0` unless specified, learned values here denote zeros of the expected clipped
error. For symmetric rewards the signs are equiprobable and unchanged values refer to a nonzero
step:

* `p = 1/4`, `M = 10`: the learned value is `1/3` against the mean `5/2`, and a sure reward `1/2`
  is learned above it.
* `p = 1/4`, `M = 1`: the learned value is the mean `1/4`.
* `p = 1/4`, `M = 10`, `γ = 1/2`: the learned value is `2/3` against the value `5`.
* `p = 0` or `M = 0`: the learned value is `0`.
* The reward `±3`: the values left unchanged are exactly those of `[-2, 2]`; the reward `±1`: only
  `0`.
-/

public section

namespace CSLibExtTest.MachineLearning.StochasticApproximation.ClippedErrorsTests

open Cslib.MachineLearning.StochasticApproximation.ClippedErrors

-- `p = 1/4`, `M = 10`: the learned value is `1/3`, below the mean `5/2`.
example : (∀ v, expectedClippedError 1 10 0 (1 / 4) 0 v = 0 ↔ v = 1 / 3) ∧
    (1 : ℝ) / 3 < 1 / 4 * 10 := by
  refine ⟨fun v ↦ ?_, by norm_num⟩
  rw [((expectedClippedError_eq_zero_iff (κ := 1) (M := 10) (p := 1 / 4) (γ := 0) one_pos
    (by norm_num) (by norm_num) (by norm_num) le_rfl one_pos).1 v)]
  norm_num

-- The sure reward `1/2` has unique zero `1/2`, above `1/3` for `M = 10`, `p = 1/4`.
example : (∀ v, clip 1 (1 / 2 - v) = 0 ↔ v = 1 / 2) ∧
    ∀ v, expectedClippedError 1 10 0 (1 / 4) 0 v = 0 → v < 1 / 2 := by
  obtain ⟨h1, h2⟩ := clip_sure_and_learned_lt (κ := 1) one_pos (1 / 2)
  exact ⟨h1, h2 10 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

-- `p = 1/4`, `M = 1`: the learned value is the mean `1/4`.
example : ∀ v, expectedClippedError 1 1 0 (1 / 4) 0 v = 0 ↔ v = 1 / 4 := by
  intro v
  rw [((expectedClippedError_eq_zero_iff (κ := 1) (M := 1) (p := 1 / 4) (γ := 0) one_pos
    (by norm_num) (by norm_num) (by norm_num) le_rfl one_pos).1 v)]
  norm_num

-- `p = 1/4`, `M = 10`, `γ = 1/2`: the learned value is `2/3`, against the value `5`.
example : (∀ v, expectedClippedError 1 10 0 (1 / 4) (1 / 2) v = 0 ↔ v = 2 / 3) ∧
    (1 : ℝ) / 4 * 10 / (1 - 1 / 2) = 5 := by
  refine ⟨fun v ↦ ?_, by norm_num⟩
  rw [((expectedClippedError_eq_zero_iff (κ := 1) (M := 10) (p := 1 / 4) (γ := 1 / 2) one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 v)]
  norm_num

-- `p = 0`: the learned value is `0`.
example (M : ℝ) (hM : 0 ≤ M) : ∀ v, expectedClippedError 1 M 0 0 0 v = 0 ↔ v = 0 := by
  intro v
  rw [((expectedClippedError_eq_zero_iff (κ := 1) (p := 0) (γ := 0) one_pos hM le_rfl
    (by norm_num) le_rfl one_pos).1 v)]
  norm_num

-- `M = 0`: the learned value is `0`.
example : ∀ v, expectedClippedError 1 0 0 (1 / 4) 0 v = 0 ↔ v = 0 := by
  intro v
  rw [((expectedClippedError_eq_zero_iff (κ := 1) (M := 0) (p := 1 / 4) (γ := 0) one_pos le_rfl
    (by norm_num) (by norm_num) le_rfl one_pos).1 v)]
  norm_num

-- The reward `±3`: the values left unchanged are exactly those of `[-2, 2]`.
example : {v | expectedClippedError 1 3 (-3) (1 / 2) 0 v = 0} = Set.Icc (-2) 2 := by
  rw [(expectedClippedError_symmetric (κ := 1) (M := 3) one_pos (by norm_num)).1]
  norm_num

-- The reward `±1`: only `0` is left unchanged.
example : {v | expectedClippedError 1 1 (-1) (1 / 2) 0 v = 0} = {0} := by
  rw [(expectedClippedError_symmetric (κ := 1) (M := 1) one_pos le_rfl).1]
  norm_num

end CSLibExtTest.MachineLearning.StochasticApproximation.ClippedErrorsTests
