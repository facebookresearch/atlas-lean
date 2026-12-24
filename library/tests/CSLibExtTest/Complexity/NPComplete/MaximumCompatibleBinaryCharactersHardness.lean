/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumCompatibleBinaryCharactersHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters: tests

The map from graphs to character matrices on small graphs. The edge `0 - 1` with a third vertex
`2` has the two pairs `0, 2` and `1, 2` that are not joined, so its matrix has `2 + 3 · 2 = 8`
species, one column per vertex, and the bound `2`; the characters of `0` and `1` are compatible,
so it is a yes-instance. The two edges `0 - 1` and `2 - 3` with a fifth vertex `4` have no clique
on three vertices, and their matrix is a no-instance. An edge listed in both orientations, and a
graph with more than `2 |E| + 2` vertices, go to the instance without species. NP-hardness follows
from the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumCompatibleBinaryCharactersHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MaximumCompatibleBinaryCharacters
open Cslib.Bioinformatics.Phylogenetics.Splits (FourGametes)
open Cslib.Complexity

example : image (3, [(0, 1)]) = (8, [[false, false, true, false, true, false, false, false],
    [false, false, false, false, false, true, false, true],
    [false, false, false, true, true, false, true, true]], 2) := by
  decide

example : image (3, [(0, 1), (1, 0)]) = (0, [], 0) := by
  decide

example : image (5, []) = (0, [], 0) := by
  decide

example : maximumCompatibleBinaryCharactersDec (bitEncode (image (3, [(0, 1)]))) = true := by
  have h : image (3, [(0, 1)]) = (8, [[false, false, true, false, true, false, false, false],
      [false, false, false, false, false, true, false, true],
      [false, false, false, true, true, false, true, true]], 2) := by
    decide
  rw [h]
  simp only [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide⟩, {0, 1}, by decide, ?_⟩
  unfold FourGametes character
  decide

example : maximumCompatibleBinaryCharactersDec (bitEncode (image (5, [(0, 1), (2, 3)]))) =
    false := by
  simp only [maximumCompatibleBinaryCharactersDec, bitDecode_bitEncode, decide_eq_false_iff_not,
    not_and]
  intro _
  unfold MaximumCompatibleBinaryCharactersFeasible FourGametes character
  decide

-- SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters, so the problem is
-- NP-hard.
example : NPHard maximumCompatibleBinaryCharactersDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_maximumCompatibleBinaryCharacters

end CSLibExtTest.Complexity.NPComplete.MaximumCompatibleBinaryCharactersHardness
