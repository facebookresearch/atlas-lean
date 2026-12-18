/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.UpperDensityOfMeanSquare

open MetaMathlibExt.UpperDensityOfMeanSquare

-- `-log (s - 1)` tends to infinity as `s → 1⁺`.
example : Filter.Tendsto (fun s : ℝ ↦ -Real.log (s - 1)) (nhdsWithin 1 (Set.Ioi 1))
    Filter.atTop :=
  tendsto_neg_log_sub_one
