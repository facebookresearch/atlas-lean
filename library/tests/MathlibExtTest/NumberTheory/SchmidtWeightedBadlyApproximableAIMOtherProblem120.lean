/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchmidtWeightedBadlyApproximableAIMOtherProblem120

/-! # Tests for weighted badly approximable pairs -/

open MathlibExt.NumberTheory.SchmidtWeightedBadlyApproximableAIMOtherProblem120Wanted

example : weightedRoot 0 1 = 0 := by simp [weightedRoot]

example (t : ℝ) : weightedRoot 1 t = t := by simp [weightedRoot]

example : ∃ p : ℝ × ℝ, IsWeightedBadlyApproximable (1 / 3) (2 / 3) p ∧
    IsWeightedBadlyApproximable (2 / 3) (1 / 3) p :=
  schmidtWeightedBadIntersect_holds (1 / 3) (2 / 3) (2 / 3) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∃ p : ℝ × ℝ, IsWeightedBadlyApproximable 0 1 p ∧
    IsWeightedBadlyApproximable 1 0 p :=
  schmidtWeightedBadIntersect_holds 0 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∃ p : ℝ × ℝ, IsWeightedBadlyApproximable (1 / 2) (1 / 2) p ∧
    IsWeightedBadlyApproximable 0 1 p :=
  schmidtWeightedBadIntersect_holds (1 / 2) (1 / 2) 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
