/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomSignMomentComparison
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ → ℝ)
    (m : MemLp X (ENNReal.ofReal (5/2)) μ) (z : (∫ x, X x ∂μ) = 0) :=
  random_sign_moment_comparison μ X (5/2) (by norm_num) m z (-2)
