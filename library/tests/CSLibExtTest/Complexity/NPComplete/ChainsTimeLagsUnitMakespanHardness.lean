/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# Tests for single-machine makespan with chains and time lags
-/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec chainsTimeLagsUnitMakespanDec :=
  satDec_polyManyOneRed_chainsTimeLagsUnitMakespan

-- The first and last jobs on either chain have nominal times 0 and 50. The middle jobs
-- are at 31 and 37, and each lag excludes the unit processing time of the preceding job.
example : target 2 [(0, 1, 0)] =
    ([1, 1, 1, 1, 1, 1], [(0, 2, 30), (1, 3, 36), (2, 4, 18), (3, 5, 12)], 56) := by
  decide

-- Zero at either end of an edge must survive the change of encoding.
example : frame false (encodeE 2 [(0, 1), (1, 0)]) =
    bitEncode ([true, true], [([], [true]), ([true], [])]) := by decide

-- The four-clique used for malformed SAT strings is a no-instance after conversion.
example : chainsTimeLagsUnitMakespanDec (bitEncode (target 4
    (rows 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]))) = false := by
  rw [← target_correct (by decide)]
  exact col3Dec_noCol
