/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TreeSegmentDistance
import MathlibExtTest.Combinatorics.SimpleGraph.TreeMetric
import Mathlib.Tactic.NormNum

/-! # The segment formula on a tripod -/

@[expose] public section

open MathlibExtTest.Biology.Phylogenetics.Buneman

-- The three tips of an equilateral tripod have pairwise distance one. Relative to two tips,
-- the third has foot and height both one half. Use each endpoint in turn as the marked point;
-- this exercises both signs of the absolute value.
example (y : Fin 3) (hy : y = 0 ∨ y = 1) :
    discreteMetric y 2 = 1 / 2 + |1 / 2 - (y.val : ℝ)| := by
  apply fourPointCondition_discreteMetric.dist_eq_height_add_abs_sub
    (U := 0) (V := 1) (l := 0) (r := 1)
  case hs =>
    intro i j
    simp [discreteMetric, eq_comm]
  case hY => simp [discreteMetric]
  case hUV => norm_num [discreteMetric]
  case hUY => rcases hy with rfl | rfl <;> norm_num [discreteMetric]
  case hVY => rcases hy with rfl | rfl <;> norm_num [discreteMetric]
  case hUX => norm_num [discreteMetric]
  case hVX => norm_num [discreteMetric]
