/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegrityPreservingCutMemNP

/-!
# Tests for INTEGRITY PRESERVING CUT membership in NP

Exercise the verifier on a nontrivial side, on isolated vertices and on malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegrityPreservingCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

example : integrityPreservingCutDec ∈ Cslib.Complexity.NP := integrityPreservingCut_mem_NP

-- The root of the first side is `1`, not the first key. Repeated terminals are allowed.
private def input : IntegrityPreservingCutInstance := (3, [(1, 0)], [1, 1], [2])

private def witness : Certificate := ([(0, 1)], [(0, 1), (1, 0)], [(2, 0)])

example : verify (bitEncode input, bitEncode witness) = true := by
  simp only [verify, raw_eq (bitDecode_bitEncode input) (bitDecode_bitEncode witness),
    bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  decide

-- Equal depths leave no way to descend, even though the edge exists.
example : check input ([(0, 1)], [(0, 0), (1, 0)], [(2, 0)]) = false := by decide

-- Two isolated vertices suffice, but the two lists must be disjoint, exhaustive and nonempty.
example : check (2, [], [], []) ([], [(0, 0)], [(1, 0)]) = true := by decide
example : check (2, [], [], []) ([], [(0, 0)], [(0, 0)]) = false := by decide
example : check (3, [], [], []) ([], [(0, 0)], [(1, 0)]) = false := by decide
example : check (1, [], [], []) ([], [(0, 0)], []) = false := by decide

-- Strictly decreasing depths cannot substitute for a missing edge.
example : check (3, [], [0], [2]) ([], [(0, 1), (1, 0)], [(2, 0)]) = false := by decide

-- Both orientations of one edge violate the simple-edge requirement.
example : check (2, [(0, 1), (1, 0)], [], [])
    ([(0, 1), (1, 0)], [(0, 0)], [(1, 0)]) = false := by decide

-- A terminal outside the vertex range and an undecodable certificate both fail.
example : check (3, [(1, 0)], [3], [2]) witness = false := by decide
example : verify (bitEncode input, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.IntegrityPreservingCutMemNP
