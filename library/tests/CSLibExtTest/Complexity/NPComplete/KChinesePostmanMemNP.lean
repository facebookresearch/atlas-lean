/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KChinesePostmanMemNP

/-!
# k-CHINESE POSTMAN belongs to NP: tests

The theorem in the form stated for the problem; the check of certificates on small instances; and
the verifier on encoded instances and certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.KChinesePostmanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KChinesePostman

-- The theorem, in the form stated for the problem.
example : kChinesePostmanDec ∈ Cslib.Complexity.NP :=
  kChinesePostman_mem_NP

-- The edge `0 - 1` of length `1`, depot `0`, `k` cycles and bound `B`. Adapted from `edge` in
-- `CSLibExtTest.Complexity.NPComplete.KChinesePostmanDefs`, with the depot fixed at `0`.
private abbrev edge (k B : ℕ) : KChinesePostmanInstance := (2, [(0, 1, 1)], 0, k, B)

-- Out along the edge and back, with step lengths `1, 1` and slack `B - 2`; the walk of
-- `edge_cycle` in the same test file.
private abbrev outAndBack (B : ℕ) : Certificate :=
  ([([(false, 0, true), (false, 0, false)], [1, 1], B - 2)], [(false, 0)])

example : check (edge 1 2) (outAndBack 2) = true := by decide

-- With three cycles allowed, one walk still suffices: the others are empty.
example : check (edge 3 5) (outAndBack 5) = true := by decide

-- The walk has length `2`, more than the bound `1`.
example : check (edge 1 1) (outAndBack 1) = false := by decide

-- A walk that does not return to the depot.
example : check (edge 1 2) ([([(false, 0, true)], [1], 1)], [(false, 0)]) = false := by decide

-- More walks than cycles allowed.
example : check (edge 1 4)
    ([([(false, 0, true), (false, 0, false)], [1, 1], 2),
      ([(false, 0, true), (false, 0, false)], [1, 1], 2)], [(false, 0)]) = false := by decide

-- The index list must list every edge.
example : check (edge 1 2) ([([(false, 0, true), (false, 0, false)], [1, 1], 0)], []) = false := by
  decide

-- The verifier on encodings.
example : verify (bitEncode (edge 1 2), bitEncode (outAndBack 2)) = true := by decide +kernel

example : verify (bitEncode (edge 1 1), bitEncode (outAndBack 1)) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.KChinesePostmanMemNP
