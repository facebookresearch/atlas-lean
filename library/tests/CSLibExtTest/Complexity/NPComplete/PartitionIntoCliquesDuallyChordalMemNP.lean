/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalMemNP
meta import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalMemNP
meta import MathlibExt.Computability.Complexity

/-!
# Tests for PARTITION INTO CLIQUES on dually chordal graphs membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete PartitionIntoCliques PartitionIntoCliquesDuallyChordal

-- The star with centre `0` and leaves `1, 2` (a tree, so dually chordal) needs two cliques: link
-- `1` to `0`, and `2` stays a block of its own.
example : linksOk 3 2 1 [(0, 1), (0, 2)] [(1, 0)] = true := by
  decide

-- One clique is not enough: linking both leaves to the centre joins two non-adjacent leaves.
example : linksOk 3 1 2 [(0, 1), (0, 2)] [(1, 0), (2, 0)] = false := by
  decide

-- A representative cannot itself be linked away.
example : linksOk 3 1 2 [(0, 1), (1, 2)] [(0, 1), (1, 2)] = false := by
  decide

-- A link must be an edge.
example : linksOk 3 2 1 [(0, 1), (0, 2)] [(1, 2)] = false := by
  decide

-- The counts must add up: `K + D = n`.
example : linksOk 3 1 1 [(0, 1), (0, 2)] [(1, 0)] = false := by
  decide

-- The full verifier on the star: vertices `1, 2, 0` in this order, each with the maximum
-- neighbour `0`, certify that the star is dually chordal, and the links certify two cliques.
-- The verifier is reduced to the decoded check, which `decide` evaluates.
example : verify (bitEncode ((3, [(0, 1), (0, 2)], 2) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 1, [(1, 0)], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 2, 0)]) :
      Cert)) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rw [checkRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [Check, DuallyChordalRaw.orderingOK_iff, DuallyChordalRaw.joined_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp⟩

-- With `K = 1` the verifier rejects every link list; here the two leaves are not adjacent.
example : verify (bitEncode ((3, [(0, 1), (0, 2)], 1) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 2, [(1, 0), (2, 0)], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 2, 0)]) :
      Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rw [Bool.eq_false_iff, ne_eq, checkRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [Check, DuallyChordalRaw.orderingOK_iff, DuallyChordalRaw.joined_iff]
  exact fun ⟨_, _, h, _⟩ => absurd h (by decide)

-- A row naming a non-neighbour as maximum neighbour is rejected: `2` is not adjacent to `1`.
example : verify (bitEncode ((3, [(0, 1), (0, 2)], 2) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 1, [(1, 0)], [(0, 1, 2, 0), (1, 2, 0, 1), (2, 0, 2, 0)]) :
      Cert)) = false := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rw [Bool.eq_false_iff, ne_eq, checkRaw_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [Check, DuallyChordalRaw.orderingOK_iff, DuallyChordalRaw.joined_iff]
  exact fun ⟨_, _, _, _, _, _, _, h, _⟩ => absurd (h (1, 2, 0, 1) (by simp)).1 (by decide)

-- The same three certificates, run through the compiled verifier.
#guard verify (bitEncode ((3, [(0, 1), (0, 2)], 2) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 1, [(1, 0)], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 2, 0)]) :
      Cert)) = true
#guard verify (bitEncode ((3, [(0, 1), (0, 2)], 1) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 2, [(1, 0), (2, 0)], [(0, 1, 2, 0), (1, 2, 2, 0), (2, 0, 2, 0)]) :
      Cert)) = false
#guard verify (bitEncode ((3, [(0, 1), (0, 2)], 2) : PartitionIntoCliquesInstance),
    bitEncode (([(0, 1), (0, 2)], 1, [(1, 0)], [(0, 1, 2, 0), (1, 2, 0, 1), (2, 0, 2, 0)]) :
      Cert)) = false

-- An undecodable bit string is a no-instance.
example : partitionIntoCliquesDuallyChordalDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesDuallyChordalMemNP
