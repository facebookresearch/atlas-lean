/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinations
import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsSingleton

namespace MetaMathlibExt

open PerfectSubsetSumCover

-- The only odd multiples of 2 modulo 4 are 2 itself.
private theorem oddCombinations_two : oddCombinations ({2} : Finset (ZMod 4)) = {0, 2} := by
  ext x
  rw [mem_oddCombinations_singleton_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨c, ⟨k, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      have h : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
      rw [add_zsmul, mul_comm (2 : ℤ) k, mul_zsmul, one_zsmul, h, smul_zero, zero_add]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, ⟨0, by decide⟩, (one_zsmul (2 : ZMod 4)).symm⟩

-- Reduction modulo 2 rules out 2 as an odd multiple of 1.
private theorem two_not_mem_oddCombinations_one :
    (2 : ZMod 4) ∉ oddCombinations ({1} : Finset (ZMod 4)) := by
  rw [mem_oddCombinations_singleton_iff]
  rintro (h | ⟨c, ⟨k, rfl⟩, h⟩)
  · exact (by decide : (2 : ZMod 4) ≠ 0) h
  · let p := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hp : p (2 : ZMod 4) = 0 := by decide
    have h₂ : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    have h01 := congrArg p h
    rw [hp, map_zsmul, map_one, add_zsmul, mul_comm (2 : ℤ) k, mul_zsmul,
      h₂, smul_zero, one_zsmul, zero_add] at h01
    exact zero_ne_one h01

-- Independent intersection check for two nonempty disjoint parts of the cover {1, 2}.
example : oddCombinations ({1} : Finset (ZMod 4)) ∩ oddCombinations {2} = {0} := by
  rw [oddCombinations_two]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, rfl | rfl⟩
    · rfl
    · exact (two_not_mem_oddCombinations_one hx).elim
  · rintro rfl
    exact ⟨zero_mem_oddCombinations _, Or.inl rfl⟩

-- Overlapping parts can have a common nonzero odd combination.
example : (2 : ZMod 4) ∈ oddCombinations {2} ∩ oddCombinations {2} := by
  rw [oddCombinations_two]
  simp

-- Client of both conclusions, with the cover supplied by the public API.
example : (oddCombinations ({1} : Finset (ZMod 4)) ∩ oddCombinations {2} = {0}) ∧
    ((2 : ZMod 4) ∉ oddCombinations {1}) := by
  obtain ⟨hinter, hnot⟩ := oddCombinations_inter_of_isPerfectCover (n := 2)
    (by decide) isPerfectCover_zmod_four.1
  exact ⟨hinter {1} {2} (by decide) (by decide) (by decide),
    hnot {1} (by decide) 2 (by decide) (by decide)⟩

end MetaMathlibExt
