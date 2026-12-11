/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdInfluenceCoarea
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open MeasureTheory

example (f : BoolCube 1 → ℝ) :
    (∫ t : ℝ, boolTotalInfluence (fun x => if t<f x then 1 else -1)) =
      𝔼 x, |f x-f (flipCoord x 0)| := by
  simpa using (threshold_influence_coarea f).2
