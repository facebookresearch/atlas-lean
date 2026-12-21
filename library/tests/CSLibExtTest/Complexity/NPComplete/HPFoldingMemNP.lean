/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.HPFoldingMemNP

/-!
# Tests for the square-lattice HP verifier

Three sides of a unit square bring the two ends of `HPPH` into contact. The same contact
cannot count twice, and the loop indices cannot omit a residue to hide a collision.
-/

namespace CSLibExtTest.Complexity.NPComplete.HPFoldingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HPFolding

example : hpFoldingDec 2 ∈ Cslib.Complexity.NP := hpFolding2D_mem_NP

private def square : List (ℕ × ℕ) := [(0, 0), (1, 0), (1, 1), (0, 1)]

private def input (k : ℕ) := bitEncode ([true, false, false, true], k)

private def witness (r : List ℕ) (a b : List (ℕ × ℕ)) := bitEncode (r, a, b)

example : verify (input 1, witness [0, 1, 2, 3] square [(0, 3)]) = true := by
  decide +kernel

example : verify (input 2, witness [0, 1, 2, 3] square [(0, 3), (0, 3)]) = false := by
  decide +kernel

example : verify (input 0, witness [0, 1, 3] square []) = false := by
  decide +kernel

example : verify (input 0, witness [0, 1, 2, 3] [(0, 0), (1, 0), (0, 0), (0, 1)] []) = false := by
  decide +kernel

example : verify (bitEncode (([], 0) : HPFoldingInstance), witness [0] [] []) = true := by
  decide +kernel

example : verify ([], witness [0] [] []) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.HPFoldingMemNP
