/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AdjacentTranspositionWordLength

/-!
# Tests for the adjacent-transposition word length of a permutation

- On three letters there are two adjacent transpositions; on one letter there are none.
- The transposition of the first and last of three letters has three inversions, so its word
  distance from the identity in the adjacent transpositions is `3`.
- The reversal of four letters has `6 = 4 · 3 / 2` inversions, so its word distance is `6`.
-/

namespace MathlibExtTest.GroupTheory.AdjacentTranspositionWordLength

open WantedExt.GroupTheory.SymmetricGroupCayley
open MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted (wordDist)
open MetaMathlibExt (permInversionCount)

example : (adjacentTranspositionSet 3).card = 2 := by decide

example : adjacentTranspositionSet 1 = ∅ := by decide

example : wordDist (adjacentTranspositionSet 3) 1 (Equiv.swap 0 2) = 3 := by
  rw [wordDist_adjacentTranspositions_eq_permInversionCount 3 (by decide)]
  exact_mod_cast (by decide : permInversionCount (Equiv.swap (0 : Fin 3) 2) = 3)

example : wordDist (adjacentTranspositionSet 4) 1 Fin.revPerm = 6 := by
  rw [wordDist_adjacentTranspositions_eq_permInversionCount 4 (by decide)]
  exact_mod_cast (by decide : permInversionCount (Fin.revPerm : Equiv.Perm (Fin 4)) = 6)

end MathlibExtTest.GroupTheory.AdjacentTranspositionWordLength
