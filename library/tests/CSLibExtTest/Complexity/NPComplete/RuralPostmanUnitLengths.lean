/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RuralPostmanUnitLengths

namespace MetaMathlibExt.Complexity.NPComplete.RuralPostmanUnitLengths

open MetaMathlibExt.BitstringEncoding
open RuralPostman (RuralPostmanInstance)

example : ruralPostmanUnitLengthsDec ∈ Cslib.Complexity.NP :=
  ruralPostmanUnitLengths_npComplete.1

-- The length restriction also applies to edges outside the required set.
example : units (bitEncode ((3, [(0, 1, 1), (1, 2, 1)], [(0, 1)], 2) : RuralPostmanInstance)) =
    true := by decide
example : units (bitEncode ((3, [(0, 1, 1), (1, 2, 0)], [(0, 1)], 2) : RuralPostmanInstance)) =
    false := by decide

-- A singleton path gives two required edges and two spokes. Empty and oversized vertex
-- sets are rejected before enumeration.
example : output (1, []) =
    (4, [(1, 0, 1), (3, 2, 1), (1, 2, 1), (3, 0, 1)], [(1, 0), (3, 2)], 4) := by decide
example : output (0, []) = bad := by decide
example : output (1000, [(0, 1)]) = bad := by decide

-- Listing a reverse copy makes the output malformed as well.
example : ¬ WellFormed (output (2, [(0, 1), (1, 0)])) := by
  unfold WellFormed RuralPostman.WellFormed
  decide

end MetaMathlibExt.Complexity.NPComplete.RuralPostmanUnitLengths
