/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Multiple

/-!
# A constraint from a possible prime in a symmetric quotient
-/

open DistinguishingSet MulAction Equiv Finset

example {Y : Type} [Fintype Y] [DecidableEq Y] {P : Subgroup (Perm Y)}
    (h₂ : IsMultiplyPretransitive P Y 2) (h : ¬alternatingGroup Y ≤ P)
    (hn : Fintype.card Y = 4096) :
    ∃ (A : Finset Y) (t m : ℕ), fixingSubgroup P (A : Set Y) = ⊥ ∧
      #A ≤ t + 2048 ∧ 0 < m ∧ (5 ≤ t → 5 ∣ m ∨ 16 ≤ m) := by
  obtain ⟨A, t, b, m, hf, ha, _, hb, hm, _, hpr⟩ :=
    multiple_base h₂ h (s := 4) (k := 27) (by decide) (by rw [hn]; decide) (by rw [hn]; decide)
  exact ⟨A, t, m, hf, by omega, hm, hpr 5 (by decide)⟩
