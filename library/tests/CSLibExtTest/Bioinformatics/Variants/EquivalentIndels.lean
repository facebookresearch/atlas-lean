/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Variants.EquivalentIndels

/-! # Tests for equivalent indels and their UPS coordinates -/

open Cslib.Bioinformatics.Variants

-- Inserting into the empty word and deleting the entire word select the same longer word.
example : IndelCall.longer [] ⟨.insertion, 0, [1, 2]⟩ = [1, 2] ∧
    IndelCall.longer [1, 2] ⟨.deletion, 0, [1, 2]⟩ = [1, 2] := by decide

-- The cut is admissible and leaves the same word, but the proposed block is wrong.
example : ¬ (⟨.deletion, 0, [1]⟩ : IndelCall ℕ).Equivalent [1, 1] ⟨.deletion, 1, [2]⟩ := by
  rw [IndelCall.equivalent_iff (by decide)]
  decide

/-- The equivalent insertions of the source's Table 1: on `GTCTA`, inserting `TC` after the first
letter and `CT` after the fourth both give `GTCTCTA`. -/
example : (⟨.insertion, 1, "TC".toList⟩ : IndelCall Char).Equivalent "GTCTA".toList
    ⟨.insertion, 4, "CT".toList⟩ := by
  decide

/-- The equivalent deletions of the source's Table 1: on `ACTGTTGTG`, deleting `TGT` after the
second letter and `TTG` after the fourth both give `ACTGTG`. -/
example : (⟨.deletion, 2, "TGT".toList⟩ : IndelCall Char).Equivalent "ACTGTTGTG".toList
    ⟨.deletion, 4, "TTG".toList⟩ := by
  decide

/-- Deleting `CTG` after the first letter of `ACTGTTGTG` gives `ATTGTG`, not `ACTGTG`. -/
example : ¬ (⟨.deletion, 1, "CTG".toList⟩ : IndelCall Char).Equivalent "ACTGTTGTG".toList
    ⟨.deletion, 2, "TGT".toList⟩ := by
  decide

/-- A deletion must delete the letters of the reference at its position. -/
example : ¬ (⟨.deletion, 2, "GTT".toList⟩ : IndelCall Char).IsValid "ACTGTTGTG".toList := by
  decide

/-- An insertion and a deletion are never equivalent. -/
example : ¬ (⟨.insertion, 0, "A".toList⟩ : IndelCall Char).Equivalent "AA".toList
    ⟨.deletion, 0, "A".toList⟩ := by
  decide

/-- The two insertions of the source's dbSNP example, `GAAA` after the second letter and `AAGA`
after the twentieth letter of `AGGAAAGAAAGAAAGAAAGAG`, have the same UPS coordinate. -/
example : upsCoordinate "AGGAAAGAAAGAAAGAAAGAG".toList ⟨.insertion, 2, "GAAA".toList⟩ =
    upsCoordinate "AGGAAAGAAAGAAAGAAAGAG".toList ⟨.insertion, 20, "AAGA".toList⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hups⟩ := equivalent_indels_are_cyclic_permutations
    "AGGAAAGAAAGAAAGAAAGAG".toList ⟨.insertion, 2, "GAAA".toList⟩ (by decide)
  exact (hups _ (by decide)).1 (by decide)

/-- The UPS coordinate of the insertion of `TC` after the first letter of `GTCTA` is
`(insertion, TC, 1, 4)`: the region of equivalence is `[1, 4]` and the string at `1` is `TC`. -/
example : upsCoordinate "GTCTA".toList ⟨.insertion, 1, "TC".toList⟩ =
    (.insertion, "TC".toList, 1, 4) := by
  obtain ⟨a, b, d₁, hups, -, -, -, hcls, -⟩ := equivalent_indels_are_cyclic_permutations
    "GTCTA".toList ⟨.insertion, 1, "TC".toList⟩ (by decide)
  obtain ⟨-, ha1, h1b, h1⟩ := (hcls ⟨.insertion, 1, "TC".toList⟩).1 (by decide)
  obtain ⟨-, -, h4b, -⟩ := (hcls ⟨.insertion, 4, "CT".toList⟩).1 (by decide)
  dsimp only at ha1 h1b h1 h4b hups
  have hlen : d₁.length = 2 := by
    have := congrArg List.length h1
    simpa using this.symm
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · -- `a = 0` would make inserting `d₁ = CT` at `0` equivalent, which it is not.
    have hd₁ : d₁ = "CT".toList := by
      rw [← List.rotate_length d₁, hlen, show 2 = 1 + 1 from rfl, ← List.rotate_rotate,
        ← h1]
      rfl
    subst hd₁
    exact absurd ((hcls ⟨.insertion, 0, "CT".toList⟩).2 ⟨rfl, le_rfl, Nat.zero_le b, rfl⟩)
      (by decide)
  · simp only [Nat.sub_self, List.rotate_zero] at h1
    subst h1
    obtain rfl | h5 : b = 4 ∨ 5 ≤ b := by omega
    · exact hups
    · -- `b ≥ 5` would make inserting `TC` at `5` equivalent, which it is not.
      exact absurd ((hcls ⟨.insertion, 5, "TC".toList⟩).2 ⟨rfl, by decide, h5, rfl⟩)
        (by decide)

/-- Moving along the region: the insertions of `TC` at `1` and `CT` at `4` into `GTCTA` have the
strings `u ++ v` and `v ++ u` for `u = T` and `v = C`, and the stretch `TCT` between them is
`(u v)^1 u`. -/
example : ∃ (u v : List Char) (k : ℕ), "TC".toList = u ++ v ∧ "CT".toList = v ++ u ∧
    ("GTCTA".toList.drop 1).take (4 - 1) = (List.replicate k (u ++ v)).flatten ++ u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj, -⟩ := equivalent_indels_are_cyclic_permutations
    "GTCTA".toList ⟨.insertion, 1, "TC".toList⟩ (by decide)
  exact (hconj ⟨.insertion, 1, "TC".toList⟩ ⟨.insertion, 4, "CT".toList⟩ (by decide) (by decide)
    (by decide)).2
