/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineTestDuality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (m : MemLp X ⊤ μ) (r : Set.Icc (0 : ℝ) 1) :=
  affine_test_duality μ (p := 1) (q := ⊤) (by norm_num) le_top X m r
