/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.RegisterSufficiencyMemNP

/-!
# Tests for REGISTER SUFFICIENCY membership
-/

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyMemNP

open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency
open MetaMathlibExt.BitstringEncoding

example : registerSufficiencyDec ∈ Cslib.Complexity.NP := registerSufficiency_mem_NP

-- The certificate for an edgeless graph names no vertex, even for a large vertex count.
example : check ((2 ^ 40, [], 2 ^ 40), []) = true := by decide

-- The final outputs include every isolated vertex.
example : check ((3, [], 2), []) = false := by decide

-- Value 0 must survive the computation of 1 for the join at 2, so one register is too few.
example : check ((4, [(2, 0), (2, 1)], 2), [0, 1, 2]) = true := by decide

example : check ((3, [(2, 0), (2, 1)], 1), [0, 1, 2]) = false := by decide

-- An operand cannot come after its use or be missing from the list.
example : check ((4, [(2, 0), (2, 1)], 2), [0, 2, 1]) = false := by decide

example : check ((4, [(2, 0), (2, 1)], 2), [0, 2]) = false := by decide

-- A repeated arc is rejected.
example : check ((2, [(1, 0)], 2), [0, 1]) = true := by decide

example : check ((2, [(1, 0), (1, 0)], 2), [0, 1]) = false := by decide

-- Malformed input has no accepting witness.
example : registerSufficiencyDec [] = false := by
  have h : bitDecode (α := RegisterSufficiencyInstance) [] = none := rfl
  simp [registerSufficiencyDec, h]

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyMemNP
