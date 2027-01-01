/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Clustering.CCCBijections

/-! # Boundary cases for the two suffix tree bijections -/

namespace Cslib.Bioinformatics.CCC.Tests

variable {R C : ℕ} {α : Type*} [Finite α] [DecidableEq α] (A : Fin R → Fin C → α)

-- A branch beginning at the left boundary always survives the MaxNode test.
example {p : List (Symbol R α)} (hp : p ∈ branchLabels A) (h : (decode A p).first = 0) :
    p ∈ maxNodes A := by
  apply ((decode_bijOn_branches_and_maxNodes A).2.1 p hp).mpr
  simp [h]

-- With no columns or too few rows, even the larger domain of the first bijection is empty.
example (h : R < 2 ∨ C = 0) : branchLabels A = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hx : RightClosed A (decode A p) := (decode_bijOn_branches_and_maxNodes A).1.mapsTo hp
  obtain ⟨card, pos, bound, _⟩ := hx.1
  have size : (decode A p).rowIds.card ≤ R := by simpa using (decode A p).rowIds.card_le_univ
  omega

-- Every maximal rectangle has exactly one surviving label, including for repeated rows.
example {x : Rectangle R} (hx : Maximal A x) : ∃! p, p ∈ maxNodes A ∧ decode A p = x := by
  have bij := (decode_bijOn_branches_and_maxNodes A).2.2
  obtain ⟨p, hp, rfl⟩ := bij.surjOn hx
  exact ⟨p, ⟨hp, rfl⟩, fun _ h => bij.injOn h.1 hp h.2⟩

end Cslib.Bioinformatics.CCC.Tests
