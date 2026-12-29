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

-- The certificate for an edgeless graph needs no rows, even for a large vertex count.
example : Accept (2 ^ 40, [], 2 ^ 40) ([0], [], 0, 2 ^ 40, []) := by
  simp [Accept, Distinct, RowsOK]

-- The final outputs include every isolated vertex.
example : ¬ Accept (3, [], 2) ([0], [], 0, 3, []) := by
  simp [Accept]

-- Timestamps may have gaps. Value 0 must survive the computation of 1 for the join at 2.
private abbrev joinCert (s : List ℕ) : Cert :=
  ([0, 1, 2], [0, 1], 2, 2, [(0, 0, [0]), (1, 2, s), (2, 3, [2])])

example : Accept (4, [(2, 0), (2, 1)], 2) (joinCert [0, 1]) := by
  simp [Accept, Distinct, RowsOK, Covers, Operand, List.getD_eq_getElem?_getD]

example : ¬ Accept (4, [(2, 0), (2, 1)], 2) (joinCert [1]) := by
  simp [Accept, Distinct, RowsOK, Covers, Operand, List.getD_eq_getElem?_getD]

-- Omitting the index of a duplicate cannot hide it from the verifier.
example : ¬ Distinct [0] [(1, 0), (1, 0)] ((0, 0) : ℕ × ℕ) := by
  simp [Distinct]

-- Malformed input has no accepting witness.
example : registerSufficiencyDec [] = false := by
  have h : bitDecode (α := RegisterSufficiencyInstance) [] = none := rfl
  simp [registerSufficiencyDec, h]

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyMemNP
