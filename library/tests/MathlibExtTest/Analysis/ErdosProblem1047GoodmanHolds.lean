/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1047GoodmanHolds

/-! # Tests for Goodman's sublevel set

The examples exercise the component count and the non-convex component conclusion.
-/

open Polynomial
open MathlibExt.Analysis.ErdosProblem1047Wanted

example : (componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
    ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4))).ncard = 3 :=
  goodman_holds.1

example : ∃ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
    ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), ¬ Convex ℝ t :=
  goodman_holds.2

example : ¬ ∀ t ∈ componentsIn (strictSublevelSet ((X ^ 2 + 1) * (X - C 2) ^ 2)
    ((5 : ℝ) ^ ((3 : ℝ) / 2) / 4)), Convex ℝ t := by
  obtain ⟨t, ht, hnc⟩ := goodman_holds.2
  exact fun h => hnc (h t ht)
