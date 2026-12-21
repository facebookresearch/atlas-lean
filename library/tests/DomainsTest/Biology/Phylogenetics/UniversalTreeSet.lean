/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.UniversalTreeSet

/-! # Boundary cases for normalized incompatibility -/

open WantedExt.Biology.UniversalTreeSetWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

-- The lower bound on the size of a tree set matters even without any splits.
example : minTreesForSplitSystem 2 ∅ = 1 := by
  obtain ⟨T, _⟩ := (splits_equivalence (X := Fin 2) (by decide) ∅ (by simp)).mpr (by simp)
  unfold minTreesForSplitSystem
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, fun _ => T, by simp⟩
  · apply le_csInf
    · exact ⟨1, le_rfl, fun _ => T, by simp⟩
    · exact fun _ hk => hk.1

example (n : ℕ) (hn : 2 ≤ n) : 0 < normalizedIncompatibility n ∅ :=
  (normalizedIncompatibility_pos_and_le_one n ∅ hn (by simp)).1

-- Both orientations of the same split on the smallest allowed taxon set.
example : normalizedIncompatibility 2 {{0}, {1}} ≤ 1 :=
  (normalizedIncompatibility_pos_and_le_one 2 {{0}, {1}} le_rfl (by decide)).2

-- The two crossing splits need not be displayed by the same tree.
example : 0 < normalizedIncompatibility 4 {{0, 1}, {0, 2}} ∧
    normalizedIncompatibility 4 {{0, 1}, {0, 2}} ≤ 1 :=
  normalizedIncompatibility_pos_and_le_one 4 {{0, 1}, {0, 2}} (by decide) (by decide)
