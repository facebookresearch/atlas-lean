/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoalitionalManipulationBordaMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt.BitstringEncoding

example : coalitionalManipulationBordaDec ∈ Cslib.Complexity.NP :=
  coalitionalManipulationBorda_mem_NP

-- The two ballots give scores 2, 3 and 4, so the preferred candidate 2 wins.
example : verifyBorda (bitEncode (([([0, 1, 2], 1)], [2], 2) : CoalitionalManipulationInstance),
    bitEncode ([([2, 1, 0], 2)] : List (List ℕ × ℕ))) = true := by
  simp only [verifyBorda_iff, bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq]
  exact ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, by unfold WellFormed IsRanking; decide,
    rfl, by unfold IsRanking; decide, rfl, by decide⟩

-- A tie is not enough, and claiming a larger weight cannot turn it into a win.
example : verifyBorda (bitEncode (([([0, 1, 2], 1)], [1], 2) : CoalitionalManipulationInstance),
    bitEncode ([([2, 1, 0], 1)] : List (List ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, ne_eq, verifyBorda_iff]
  simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq]
  rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, -, rfl, -, -, h⟩
  exact absurd (h 0 (by decide) (by decide)) (by decide)

example : verifyBorda (bitEncode (([([0, 1, 2], 1)], [1], 2) : CoalitionalManipulationInstance),
    bitEncode ([([2, 1, 0], 2)] : List (List ℕ × ℕ))) = false := by
  simp [Bool.eq_false_iff, verifyBorda_iff, bitDecode_bitEncode]

-- Even an otherwise winning certificate must contain a permutation for each voter.
example : verifyBorda (bitEncode (([], [2], 2) : CoalitionalManipulationInstance),
    bitEncode ([([2, 2, 0], 2)] : List (List ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, ne_eq, verifyBorda_iff]
  simp only [bitDecode_bitEncode, Option.some.injEq, Prod.mk.injEq]
  rintro ⟨_, _, _, _, -, -, rfl, hr, -⟩
  exact absurd (hr _ (List.mem_cons_self ..)) (by unfold IsRanking; decide)

example : verifyBorda ([], []) = false := by
  have h : bitDecode (α := CoalitionalManipulationInstance) [] = none := rfl
  simp [Bool.eq_false_iff, verifyBorda_iff, h]

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
