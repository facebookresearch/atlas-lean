/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramHardness

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

open Cslib.Complexity.Karp BitstringEncoding

-- The two caps have labels 4 and 5, and the edge problem has label 6.
example : vertexCoverMap (encodeKG 1 2 [true]) =
    bitEncode ((7, [(0, 4), (2, 4), (1, 5), (3, 5), (0, 6), (1, 6)], 3) :
      MinimumCompleteResearchProgramInstance) := rfl

-- On a single edge one endpoint suffices, but a cover of size zero is impossible.
example : minimumCompleteResearchProgramDec (vertexCoverMap (encodeKG 1 2 [true])) = true := by
  rw [← vertexCoverDec_eq_program, vertexCoverDec, kgDec_encodeKG_eq_true]
  refine ⟨rfl, {0}, rfl, fun i j h => ?_⟩
  have := h.1
  simp only [Finset.mem_coe, Finset.mem_singleton]
  omega

example : minimumCompleteResearchProgramDec (vertexCoverMap (encodeKG 0 2 [true])) = false := by
  rw [← vertexCoverDec_eq_program, Bool.eq_false_iff, ne_eq, vertexCoverDec,
    kgDec_encodeKG_eq_true]
  rintro ⟨_, s, hs, hc⟩
  have h : (toGraph 2 [true]).Adj 0 1 := ⟨by decide, rfl⟩
  simpa [Finset.card_eq_zero.mp hs] using hc h

-- The empty graph and zero budget are valid. A requested size above n is not.
example : vertexCoverMap (encodeKG 0 0 []) = bitEncode (coverProgram 0 [] 0) := rfl
example : vertexCoverMap (encodeKG 1 0 []) = [] := rfl

-- Missing delimiters, missing bits and trailing bits are all rejected.
example : vertexCoverMap [true, false] = [] := rfl
example : vertexCoverMap (encodeKG 1 2 []) = [] := rfl
example : vertexCoverMap (encodeKG 1 2 [true, false]) = [] := rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram
