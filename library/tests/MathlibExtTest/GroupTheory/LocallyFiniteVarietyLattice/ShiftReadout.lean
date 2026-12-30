/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ShiftReadout

/-! Check full invariance and local finiteness of the zero readout restriction. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.GroupVarietyShared (IsLocallyFiniteVariety)

example : IsFullyInvariant (laws ⊥) ∧ IsLocallyFiniteVariety (laws ⊥) :=
  ⟨laws_invariant _, laws_finite _⟩

example (i : ℕ) : ∃ w, Realizes w (fun _ ρ => entry i (weight (i + 1) ρ)) :=
  realizes_entry i (Nat.lt_succ_self i)
