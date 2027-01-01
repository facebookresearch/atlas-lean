/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SpoofLehmerFactorizationSpoofLehmerAtMostSixTables

/-! # Tests for the spoof Lehmer tables -/

open MetaMathlibExt

-- A six-factor odd row still gives a solution when the largest base comes first.
example : ∃ k, IsSpoofLehmer k (spoofOfBases ([4294967295, 3, 5, 17, 257, 65537] : List ℕ)) := by
  refine ((Set.ext_iff.mp spoofLehmer_atMostSix_tables.1 _).mpr ?_).2.1
  exact ⟨[3, 5, 17, 257, 65537, 4294967295], by decide, by decide⟩

-- Multiplicity matters: the even table includes six copies of two.
example : ∃ k, IsSpoofLehmer k (spoofOfBases (List.replicate 6 2)) := by
  refine ((Set.ext_iff.mp spoofLehmer_atMostSix_tables.2 _).mpr ?_).2.1
  exact ⟨[2, 2, 2, 2, 2, 2], by decide, rfl⟩

-- Changing just one of the six twos to a four gives no solution.
example : ¬ ∃ k, IsSpoofLehmer k (spoofOfBases ([2, 2, 2, 2, 2, 4] : List ℕ)) := by
  intro hk
  let F := spoofOfBases ([2, 2, 2, 2, 2, 4] : List ℕ)
  have hnt : ¬ IsTrivialSpoof F := fun h => (by decide : (2 : ℕ) ≠ 1) (h (2, 1) (by decide))
  have he : ¬ IsOddSpoof F := fun h => (by decide : ¬ Odd (2 : ℕ)) (h (2, 1) (by decide))
  have hm := (Set.ext_iff.mp spoofLehmer_atMostSix_tables.2 F).mp ⟨by decide, hk, hnt, he⟩
  simp only [Set.mem_ofPred_eq] at hm
  revert hm
  decide +kernel
