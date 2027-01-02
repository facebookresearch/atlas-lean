/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.VinogradovMeanValue

open MathlibExt.NumberTheory.VinogradovMeanValueWanted.NumberTheory.VinogradovMeanValue

-- No positivity hypotheses on the tuple length or degree are needed.
example (s k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    J s k =O[Filter.atTop]
      fun X ↦ (X ^ (s + ε) + X ^ ((2 * s : ℝ) - k * (k + 1) / 2 + ε) : ℝ) :=
  vinogradov_mean_value s k ε hε
