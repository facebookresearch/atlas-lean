/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.SupClosed
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ShiftLattice

/-!
# The lattice of group varieties is not locally finite

This module refutes local finiteness for the lattice of all group varieties (Kourovka 6.14,
second part). It does not address the lattice of locally finite varieties.

`LocallyFiniteVarietyLattice.shift_sequence` gives additive subgroups `A`, `B`, `D` and `S` of
`ℕ → ZMod 2` and an injective sequence of subgroups of `FreeGroup ℕ` in the lattice closure of
`laws A`, `laws B`, `laws D` and `laws S`. These law subgroups are fully invariant, so they form a
finite family of varieties with infinite lattice closure.
-/

namespace MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)

/-- Kourovka 6.14, second lattice (A. V. Kuznetsov): the lattice of all varieties of groups is
locally finite. -/
@[expose] public def varietiesLatticeLocallyFinite : Prop :=
  ∀ S : Set (Subgroup (FreeGroup ℕ)), S.Finite → (∀ N ∈ S, IsFullyInvariant N) →
    (latticeClosure S).Finite

/--
Resolved false: the Kourovka Archive answers 6.14 "No, they are not", citing Anokhin (1999); for the
second lattice, some finite set of varieties of groups generates an infinite sublattice. Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.14 (A. V. Kuznetsov);
resolution: M. I. Anokhin, Embedding lattices in lattices of varieties of groups, Izv. Math. 63, no.
4 (1999), 649-665, Corollary 1.2 (the lattice of locally finite group varieties is not locally
finite), as stated in the zbMATH review Zbl 0966.20015; Kourovka Archive, Problem 6.14: No, they are
not (Anokhin), https://doi.org/10.1070/IM1999v063n04ABEH000250.
-/
public theorem varietiesLatticeLocallyFinite_refuted : ¬ varietiesLatticeLocallyFinite := by
  obtain ⟨A, B, D, S, f, hi, hf⟩ := LocallyFiniteVarietyLattice.shift_sequence
  refine fun h => Set.infinite_range_of_injective hi
    ((h _ (by simp) fun N hN => ?_).subset (Set.range_subset_iff.2 hf))
  rcases hN with rfl | rfl | rfl | rfl <;> exact LocallyFiniteVarietyLattice.laws_invariant _

end MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted
