/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

open MetaMathlibExt BitstringEncoding

example : sequencingToMinimizeWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  sequencingToMinimizeWeightedTardiness_mem_NP

-- Equal job descriptions still represent two different jobs. The second one costs six.
example : verify (bitEncode (α := Input) ([(2, 3, 2), (2, 3, 2)], 6),
    bitEncode (α := Certificate) (2, [0, 1], [0, 2], [0, 6])) = true := by decide

-- Omitting one job from the index loop would hide an overlap.
example : verify (bitEncode (α := Input) ([(1, 1, 2), (1, 1, 2)], 1),
    bitEncode (α := Certificate) (2, [0], [0, 0], [0, 0])) = false := by decide

example : verify (bitEncode (α := Input) ([(1, 1, 2), (1, 1, 2)], 1),
    bitEncode (α := Certificate) (2, [0, 1], [0, 0], [0, 0])) = false := by decide

-- The bound is sufficient for the unweighted lateness but not the weighted one.
example : verify (bitEncode (α := Input) ([(3, 2, 1)], 3),
    bitEncode (α := Certificate) (1, [0], [0], [2])) = false := by decide

example : verify (bitEncode (α := Input) ([], 1),
    bitEncode (α := Certificate) (0, [], [], [])) = true := by decide

-- Each charge is individually affordable but the sum exceeds the budget.
example : verify (bitEncode (α := Input) ([(2, 1, 1), (2, 1, 1)], 3),
    bitEncode (α := Certificate) (2, [0, 1], [0, 2], [1, 3])) = false := by decide

example : verify (bitEncode (α := Input) ([(1, 0, 1)], 1),
    bitEncode (α := Certificate) (1, [0], [0], [0])) = false := by decide

-- Empty job list and a noncanonical binary encoding of the positive budget two.
example : verify ([false, false], bitEncode (α := Certificate) (0, [], [], [])) = true := by
  decide

example : verify ([], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
