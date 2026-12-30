/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

/-! Test the original proposition and its refutation through the public interface. -/

open MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted
open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.GroupVarietyShared (IsLocallyFiniteVariety)

example : ¬ locallyFiniteVarietiesLatticeLocallyFinite :=
  locallyFiniteVarietiesLatticeLocallyFinite_refuted

example : ∃ S : Set (Subgroup (FreeGroup ℕ)), S.Finite ∧
    (∀ N ∈ S, IsFullyInvariant N ∧ IsLocallyFiniteVariety N) ∧ (latticeClosure S).Infinite := by
  by_contra! h
  exact locallyFiniteVarietiesLatticeLocallyFinite_refuted fun S hS hN => h S hS hN
