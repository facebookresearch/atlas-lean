/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IndependentCopySymmetrization
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hm : MemLp X (ENNReal.ofReal 3) μ) (center : (∫ x, X x ∂μ) = 0) :=
  independent_copy_symmetrization μ X 3 (by norm_num) hm center 1
