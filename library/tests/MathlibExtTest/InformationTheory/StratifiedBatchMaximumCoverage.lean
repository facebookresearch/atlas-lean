/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StratifiedBatchMaximumCoverage
import Mathlib.Tactic

open InformationTheory

-- Under the theorem’s independent-strata model with jointly iid continuous calibration and
-- future scores within each stratum, for future batch sizes one and four and five calibration
-- slots, the best allocation is two and three and its simultaneous coverage is 2/7.
example (j : ℕ) (jp : 0 < j) (jn : j < 5) :
    (j:ℝ)/(j+1)*((5-j)/(5-j+4))≤2/7 := by
  have h := (stratified_batch_maximum_coverage 5 1 4 (by norm_num) (by norm_num)
    (by decide)).2.2.2 2 (by decide) (by decide)
  have z := h.mpr (by constructor <;> right <;> norm_num) j jp jn
  convert z using 1; norm_num
