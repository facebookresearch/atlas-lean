/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IdentifyingCodeMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP

/-!
# IDENTIFYING CODE verifier tests

Exercise the certificate checks on a three-vertex path, a pair of twins, disconnected vertices,
and malformed encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.IdentifyingCodeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IdentifyingCode

private def path : IdentifyingCodeInstance := (3, [(0, 1), (2, 1)], 2)

private def witness : Certificate := ([(0, 1), (2, 1)], [(0, 0), (1, 1), (2, 2)], [0, 2])

-- The endpoint code gives the three signatures {0}, {0, 2}, {2}.
example : verify (bitEncode path, bitEncode witness) = true := by
  have h : check path witness = true := by decide
  simp [verify, raw_eq (bitDecode_bitEncode path) (bitDecode_bitEncode witness), h]

-- A single vertex needs no parent, but still needs a codeword.
example : check (1, [], 1) ([], [(0, 0)], [0]) = true := by decide
example : check (1, [], 1) ([], [(0, 0)], []) = false := by decide

-- Even taking both ends cannot separate the endpoints of a single edge.
example : check (2, [(0, 1)], 2) ([(0, 1)], [(0, 0), (1, 1)], [0, 1]) = false := by decide

-- The isolated vertices have different signatures, but there is no edge to the root.
example : check (2, [], 2) ([], [(0, 0), (1, 1)], [0, 1]) = false := by decide

-- Repeating zero instead of listing vertex one would miss the disconnected vertex.
example : check (2, [], 1) ([], [(0, 0), (0, 1)], [0]) = false := by decide

example : verify (bitEncode path, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, h⟩ := identifyingCode_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have hx : bitDecode (α := IdentifyingCodeInstance) [true] = none := rfl
  rw [← Bool.not_eq_true]
  intro hr
  have ha := (h [true]).mpr ⟨w, hw, hr⟩
  simp [identifyingCodeDec, hx] at ha

end CSLibExtTest.Complexity.NPComplete.IdentifyingCodeMemNP
