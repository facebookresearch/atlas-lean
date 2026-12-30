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

The theorem in the form stated for the problem, and the check of certificates on small instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.KChinesePostmanMemNP

open MetaMathlibExt.Complexity.NPComplete.KChinesePostman

-- The theorem, in the form stated for the problem.
example : kChinesePostmanDec ∈ Cslib.Complexity.NP :=
  kChinesePostman_mem_NP

-- The edge `0 - 1` of length `1`, depot `0`, `k` cycles and bound `B`. Adapted from `edge` in
-- `CSLibExtTest.Complexity.NPComplete.KChinesePostmanDefs`, with the depot fixed at `0`.
private abbrev edge (k B : ℕ) : KChinesePostmanInstance := (2, [(0, 1, 1)], 0, k, B)

-- Out along the edge and back, of length `2`; the walk of `edge_cycle` in the same test file.
private abbrev outAndBack : Certificate := [[(false, 0, true), (false, 0, false)]]

example : check (edge 1 2) outAndBack = true := by decide

-- With three cycles allowed, one walk still suffices: the others are empty.
example : check (edge 3 5) outAndBack = true := by decide

-- The walk has length `2`, more than the bound `1`.
example : check (edge 1 1) outAndBack = false := by decide

-- A walk that does not return to the depot.
example : check (edge 1 2) [[(false, 0, true)]] = false := by decide

-- More walks than cycles allowed.
example : check (edge 1 4) (outAndBack ++ outAndBack) = false := by decide

-- The walks must traverse every edge.
example : check (edge 1 2) [[]] = false := by decide

-- A step along an edge that the instance does not have.
example : check (edge 2 2) (outAndBack ++ [[(false, 1, true)]]) = false := by decide

end CSLibExtTest.Complexity.NPComplete.KChinesePostmanMemNP
