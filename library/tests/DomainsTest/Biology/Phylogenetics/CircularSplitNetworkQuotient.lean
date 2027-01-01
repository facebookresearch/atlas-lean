/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CircularSplitNetworkQuotient

/-! # Split-coordinate checks -/

open CircularSplitNetwork
open Domains.Biology.Phylogenetics.CircularSplitNetworks
open scoped Sym2
open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

example {m : ℕ} (s : InternalSplit m) :
    s.val ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo :=
  (mem_split_iff_isThick s.val).mpr s.property

example {m : ℕ} {C : Finset (Fin (m + 1))}
    (h : C ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo) :
    ∃ s : InternalSplit m, s.val = C :=
  ⟨⟨C, (mem_split_iff_isThick C).mp h⟩, rfl⟩

example : Fintype.card (InternalSplit 4) = 10 := by
  rw [← Nat.card_eq_fintype_card, card_internalSplit 4 (by decide)]
  decide

-- A pentagon has five diagonals, whatever its labelling.
example (π : CircularOrder 4) : (chamber π).card = 5 := card_chamber (by decide) π

-- This diagonal cuts off labels 1 and 2 in the square with the identity labelling.
example : chordSide (Equiv.refl (Fin 4)) s(0, 2) = {1, 2} := by decide

-- Swapping two labels makes the interval contain label zero;
-- the same convention keeps the opposite side rather than counting the split twice.
example : chordSide (Equiv.swap (0 : Fin 4) 1) s(0, 2) = {1, 3} := by decide

-- The same vertex occurs in two distinct pentagon chambers: {1, 2} is shared,
-- whereas {2, 3} occurs only in the first of these two labellings.
example : let A := chamberSplits (Equiv.refl (Fin 5))
          let B := chamberSplits (Equiv.swap (3 : Fin 5) 4)
          ({1, 2} : Finset (Fin 5)) ∈ A ∩ B ∧ ({2, 3} : Finset (Fin 5)) ∈ A \ B := by
  decide

example (x : Space 3) : (Finset.univ.filter fun s => coordinates x s ≠ 0).card ≤ 2 :=
  card_support_le (m := 3) (by decide) x

example (x : Space 2) : x ∉ normalizedLink 2 := by simp [normalizedLink_three]
