/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourthMomentTestTails
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (mom : MemLp (fun x => X x ^ 2) 2 μ) (pos : 0 < ∫ x, X x ^ 2 ∂μ)
    (h : (∫ x, X x ^ 4 ∂μ) ≤ 3 * (∫ x, X x ^ 2 ∂μ)^2) :=
  (fourth_moment_test_tails μ X mom 3 (by norm_num) pos h).2 ⟨1/2, by constructor <;> norm_num⟩
