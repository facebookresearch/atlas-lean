/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomWalshCovariance
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

open MeasureTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : BoolCube 2 → ℝ → ℝ) :=
  random_walsh_covariance μ X
