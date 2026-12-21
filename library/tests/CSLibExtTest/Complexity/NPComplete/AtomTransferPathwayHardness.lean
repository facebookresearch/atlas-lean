/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AtomTransferPathwayHardness
import CSLibExt.Complexity.NPComplete.AtomTransferPathway.Internal.Machine

/-! Tests of the complete grouped reachability reduction and its canonical serialization. -/

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway

open MetaMathlibExt.BitstringEncoding Internal.GroupedMachine

example : Cslib.Complexity.NPHard completeMatchingDec := completeMatching_npHard

-- Even the empty formula yields a nonempty, well-formed instance with two indexed groups.
example : bitDecode (α := GraphInput × ℕ) (assembled []) =
    some ((2, [[(0, 1)], [(0, 1)]], [0], [1]), 2) := rfl

-- A dangling bit closes no clause: only the variable-marker groups are present.
set_option maxRecDepth 4096 in
example : bitDecode (α := GraphInput × ℕ) (assembled [true]) =
    some ((4, [[(0, 1)], [(0, 1)], [(2, 3)], [(2, 3)]], [0, 2], [1, 3]), 3) := rfl

-- The first positive literal's group gains one clause arc, without changing group order.
set_option maxRecDepth 4096 in
example : bitDecode (α := GraphInput × ℕ) (assembled [true, false, false, false]) =
    some ((12, [[(0, 1)], [(0, 1), (10, 11)], [(2, 3)], [(2, 3)], [(4, 5)], [(4, 5)],
      [(6, 7)], [(6, 7)], [(8, 9)], [(8, 9)]], [0, 2, 4, 6, 8, 10], [1, 3, 5, 7, 9, 11]), 6) := rfl

end CSLibExt.Complexity.NPComplete.AtomTransferPathway
