/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted

-- The refutation supplies a finite family with infinite generated sublattice, not
-- merely an infinite interval in the subgroup lattice.
example : ∃ S : Set (Subgroup (FreeGroup ℕ)), S.Finite ∧
    (∀ N ∈ S, IsFullyInvariant N) ∧ (latticeClosure S).Infinite := by
  by_contra h
  apply varietiesLatticeLocallyFinite_refuted
  intro S hS hi
  by_contra hinf
  exact h ⟨S, hS, hi, hinf⟩
