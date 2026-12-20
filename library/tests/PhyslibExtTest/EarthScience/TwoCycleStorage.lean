/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.TwoCycleStorage
import Mathlib.Tactic.NormNum

/-!
# Checks for two-cycle storage capacity

## i. Deficits across the join
-/

open EarthScience
open Cslib.Bioinformatics.Alignment.ScoreSignificance.SingleSequence

-- In one copy the deficits are 2, 0, 3. The next interval raises 3 to 5.
example : twoCycleActiveStorage ![0, 5, 0] ![2, 0, 3] = 5 := by
  norm_num [twoCycleActiveStorage, worstRequiredStorage, deficitList, List.ofFn_succ,
    maxSegScore, max_def]

-- A shortfall of one per period accumulates for exactly two copies.
example : twoCycleActiveStorage ![1] ![2] = 2 := by
  norm_num [twoCycleActiveStorage, worstRequiredStorage, deficitList, List.ofFn_succ,
    maxSegScore, max_def]

-- A surplus never creates a negative storage requirement.
example : twoCycleActiveStorage ![2] ![1] = 0 := by
  norm_num [twoCycleActiveStorage, worstRequiredStorage, deficitList, List.ofFn_succ,
    maxSegScore, max_def]
