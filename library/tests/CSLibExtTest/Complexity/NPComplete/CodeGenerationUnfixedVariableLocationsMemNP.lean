/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations

example : codeGenerationUnfixedVariableLocationsDec ∈ Cslib.Complexity.NP :=
  codeGenerationUnfixedVariableLocations_mem_NP

-- A dangling continuation bit must fail either decoding guard.
example (w : List Bool) : verifyLayout ([true], w) = false := by
  have h : BitstringEncoding.bitDecode (α := Input) [true] = none := rfl
  simp [verifyLayout, h]

example (x : List Bool) : verifyLayout (x, [true]) = false := by
  have h : BitstringEncoding.bitDecode (α := Cert) [true] = none := rfl
  simp [verifyLayout, h]

-- Exercise the raw verifier on a backward reference and the forward target of that reference.
example : verifyLayout (BitstringEncoding.bitEncode ((0, [(0, 1), (0, 0)], 2, 2) : Input),
    BitstringEncoding.bitEncode ((2, 0, 0, [], [(1, 2, 1, 1), (0, 1, 2, 1)]) : Cert)) = true := by
  decide

-- No rows are needed for variables that never occur as targets, whatever their number.
example (m : ℕ) (hm : 0 < m) : CodeGenerationUnfixedVariableLocationsFeasible (m, [], 1, m) := by
  apply (sound (w := (0, 0, 0, [], [])) (i := (m, [], 1, m)) ?_).2
  simp [valid, hm]

-- With one unused variable, one referenced variable, and a long instruction, four bytes suffice.
example : valid (2, [(1, 0)], 1, 4) (1, 1, 0, [2], [(0, 1, 3, 2)]) := by
  simp [valid, rowOk, compatible, refAt]

-- The second byte must not coincide with the target.
example : ¬ valid (2, [(1, 0)], 1, 4) (1, 1, 0, [2], [(0, 1, 2, 1)]) := by
  simp [valid, rowOk, compatible, refAt]

-- Two references to the same variable must agree, even when each distance fits on its own.
example : ¬ valid (1, [(1, 0), (1, 0)], 5, 4)
    (2, 0, 1, [], [(0, 1, 3, 2), (1, 2, 4, 2)]) := by
  simp [valid, rowOk, compatible, refAt]

-- A row for the last instruction cannot replace a missing row for its predecessor.
example : ¬ valid (0, [(0, 0), (0, 1)], 1, 2) (2, 0, 0, [], [(1, 2, 2, 0)]) := by
  simp [valid]

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
