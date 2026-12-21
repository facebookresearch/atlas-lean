/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberSixSeven

/-! # Tests for `MathlibExt.Combinatorics.Additive.ModularSchurNumberSixSeven` -/

namespace MathlibExtTest.ModularSchurNumberSixSeven

open MetaMathlibExt

-- Positive tests for `modularSchurNumber_six` across all residue and color regimes.

example : modularSchurNumber 6 3 7 = 0 :=
  (modularSchurNumber_six 3 7 (by decide) (by decide)).1 (by decide)

example : modularSchurNumber 6 1 2 = 1 :=
  ((modularSchurNumber_six 1 2 (by decide) (by decide)).2 (by decide)).1
    (Or.inl ⟨rfl, by decide⟩)

example : modularSchurNumber 6 2 4 = 1 :=
  ((modularSchurNumber_six 2 4 (by decide) (by decide)).2 (by decide)).1
    (Or.inr ⟨by decide, by decide⟩)

example : modularSchurNumber 6 1 3 = 2 :=
  ((modularSchurNumber_six 1 3 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inl ⟨rfl, rfl⟩)

example : modularSchurNumber 6 2 5 = 2 :=
  ((modularSchurNumber_six 2 5 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inr ⟨by decide, Or.inr (by decide)⟩)

example : modularSchurNumber 6 2 6 = 3 :=
  ((modularSchurNumber_six 2 6 (by decide) (by decide)).2 (by decide)).2.2.1
    ⟨rfl, Or.inl (by decide), by decide⟩

example : modularSchurNumber 6 2 2 = 4 :=
  ((modularSchurNumber_six 2 2 (by decide) (by decide)).2 (by decide)).2.2.2.1 ⟨rfl, rfl⟩

example : modularSchurNumber 6 3 2 = 5 :=
  ((modularSchurNumber_six 3 2 (by decide) (by decide)).2 (by decide)).2.2.2.2
    ⟨by decide, Or.inr (by decide)⟩

-- Positive tests for `modularSchurNumber_seven` across all residue and color regimes.

example : modularSchurNumber 7 4 8 = 0 :=
  (modularSchurNumber_seven 4 8 (by decide) (by decide)).1 (by decide)

example : modularSchurNumber 7 1 4 = 1 :=
  ((modularSchurNumber_seven 1 4 (by decide) (by decide)).2 (by decide)).1 ⟨rfl, by decide⟩

example : modularSchurNumber 7 1 3 = 2 :=
  ((modularSchurNumber_seven 1 3 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inl ⟨rfl, rfl⟩)

example : modularSchurNumber 7 2 4 = 2 :=
  ((modularSchurNumber_seven 2 4 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inr ⟨rfl, by decide⟩)

example : modularSchurNumber 7 2 3 = 3 :=
  ((modularSchurNumber_seven 2 3 (by decide) (by decide)).2 (by decide)).2.2.1
    (Or.inl ⟨rfl, Or.inr rfl⟩)

example : modularSchurNumber 7 3 5 = 3 :=
  ((modularSchurNumber_seven 3 5 (by decide) (by decide)).2 (by decide)).2.2.1
    (Or.inr ⟨rfl, by decide⟩)

example : modularSchurNumber 7 4 5 = 4 :=
  ((modularSchurNumber_seven 4 5 (by decide) (by decide)).2 (by decide)).2.2.2.1 ⟨rfl, by decide⟩

example : modularSchurNumber 7 3 3 = 5 :=
  ((modularSchurNumber_seven 3 3 (by decide) (by decide)).2 (by decide)).2.2.2.2.1
    (Or.inl ⟨rfl, rfl⟩)

example : modularSchurNumber 7 5 5 = 5 :=
  ((modularSchurNumber_seven 5 5 (by decide) (by decide)).2 (by decide)).2.2.2.2.1
    (Or.inr ⟨rfl, by decide⟩)

example : modularSchurNumber 7 3 4 = 6 :=
  ((modularSchurNumber_seven 3 4 (by decide) (by decide)).2 (by decide)).2.2.2.2.2
    (Or.inl ⟨rfl, Or.inr rfl⟩)

example : modularSchurNumber 7 4 3 = 6 :=
  ((modularSchurNumber_seven 4 3 (by decide) (by decide)).2 (by decide)).2.2.2.2.2
    (Or.inr (Or.inl ⟨Or.inl rfl, by decide, by decide⟩))

example : modularSchurNumber 7 6 2 = 6 :=
  ((modularSchurNumber_seven 6 2 (by decide) (by decide)).2 (by decide)).2.2.2.2.2
    (Or.inr (Or.inr (by decide)))

-- Negative and edge-case tests: non-admissibility beyond the thresholds and parameter necessity.

example : ¬ HasSumFreePartitionMod 6 0 2 0 := by
  rintro ⟨c, _⟩
  exact (c 0).elim0

example : ¬ HasSumFreePartitionMod 6 2 2 5 := by
  rw [← le_modularSchurNumber_iff (by decide) (by decide)]
  have h := ((modularSchurNumber_six 2 2 (by decide) (by decide)).2 (by decide)).2.2.2.1 ⟨rfl, rfl⟩
  omega

example : ¬ HasSumFreePartitionMod 6 2 6 4 := by
  rw [← le_modularSchurNumber_iff (by decide) (by decide)]
  have h := ((modularSchurNumber_six 2 6 (by decide) (by decide)).2 (by decide)).2.2.1
    ⟨rfl, Or.inl (by decide), by decide⟩
  omega

example : ¬ HasSumFreePartitionMod 7 2 4 3 := by
  rw [← le_modularSchurNumber_iff (by decide) (by decide)]
  have h := ((modularSchurNumber_seven 2 4 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inr ⟨rfl, by decide⟩)
  omega

example : ¬ HasSumFreePartitionMod 7 3 3 6 := by
  rw [← le_modularSchurNumber_iff (by decide) (by decide)]
  have h := ((modularSchurNumber_seven 3 3 (by decide) (by decide)).2 (by decide)).2.2.2.2.1
    (Or.inl ⟨rfl, rfl⟩)
  omega

example : modularSchurNumber 6 2 2 ≠ 3 := by
  have h := ((modularSchurNumber_six 2 2 (by decide) (by decide)).2 (by decide)).2.2.2.1 ⟨rfl, rfl⟩
  omega

example : modularSchurNumber 7 1 3 ≠ 1 := by
  have h := ((modularSchurNumber_seven 1 3 (by decide) (by decide)).2 (by decide)).2.1
    (Or.inl ⟨rfl, rfl⟩)
  omega

example : modularSchurNumber 7 3 3 ≠ 6 := by
  have h := ((modularSchurNumber_seven 3 3 (by decide) (by decide)).2 (by decide)).2.2.2.2.1
    (Or.inl ⟨rfl, rfl⟩)
  omega

end MathlibExtTest.ModularSchurNumberSixSeven
