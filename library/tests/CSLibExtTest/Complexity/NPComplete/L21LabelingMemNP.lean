/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.L21LabelingMemNP

/-! # Tests of the L(2,1)-LABELING verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open MetaMathlibExt.BitstringEncoding

example : l21LabelingDec ∈ Cslib.Complexity.NP := l21Labeling_mem_NP

-- The path 0–1–2, with the first edge listed towards the middle and the other away from it.
private abbrev pathInput : L21LabelingInstance := (3, [(0, 1), (1, 2)], 3)

-- Labels `1, 3, a`. The integer 2 separates each adjacent pair for `a = 0` and `a = 1`.
private def pathRows (a : ℕ) : List Row :=
  [((0, 1), (1, 3), 2), ((1, 0), (3, 1), 2), ((1, 2), (3, a), 2), ((2, 1), (a, 3), 2)]

example : checkRows pathInput (pathRows 0) = true := by decide

-- Encode both parts of the witness, using 0, 1, 0 as the auxiliary proper coloring.
private def pathWitness (a : ℕ) : List Bool :=
  delimit (bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) ++ bitEncode (pathRows a)

private theorem verify_path (a : ℕ) :
    verify (bitEncode pathInput, pathWitness a) = checkRows pathInput (pathRows a) := by
  have pos := (positiveFields_iff (bitDecode_bitEncode pathInput)).mpr (by decide)
  simp only [verify, pathWitness, Cslib.Complexity.PolynomialEncoding.FrameLoop.firstFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit, pos,
    GraphColoring.Verification.gcCheck, bitDecode_bitEncode, Option.isSome_some,
    rawRows_eq (bitDecode_bitEncode pathInput) (bitDecode_bitEncode (pathRows a))]
  rfl

example : verify (bitEncode pathInput, pathWitness 0) = true := by
  rw [verify_path]
  decide

-- The same label on both leaves violates the distance-two constraint alone.
example : verify (bitEncode pathInput, pathWitness 1) = false := by
  rw [verify_path]
  decide

-- Omitting an orientation would let the two leaves escape comparison at their common neighbor.
example : checkRows pathInput ((pathRows 1).eraseIdx 1) = false := by decide

-- Neither an inconsistent label on a reversed edge nor a spurious separator is accepted.
example : checkRows (2, [(0, 1)], 3)
    [((0, 1), (0, 3), 2), ((1, 0), (3, 1), 2)] = false := by decide

example : checkRows (2, [(0, 1)], 3)
    [((0, 1), (2, 3), 2), ((1, 0), (3, 2), 2)] = false := by decide

-- No rows or colors need to be listed for isolated vertices. The first bit delimits the empty
-- coloring certificate; the rest is the empty list of rows.
example : verify (bitEncode ((5, [], 1) : L21LabelingInstance), delimit []) = true := by decide

example : verify (bitEncode ((0, [], 1) : L21LabelingInstance), delimit []) = false := by decide

example : verify (bitEncode ((1, [], 0) : L21LabelingInstance), delimit []) = false := by decide

example : verify ([true], delimit []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
