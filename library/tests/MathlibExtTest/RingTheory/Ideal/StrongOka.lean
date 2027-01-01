/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.StrongOka

/-! The top ideal and the strong Oka test, including over the zero ring. -/

open StrongFamilies

variable (R : Type*) [CommRing R]

/-- The family consisting of the unit ideal passes both tests. -/
example : strong ({⊤} : Set (Ideal R)) ∧ Ideal.IsOka (fun I : Ideal R ↦ I = ⊤) := by
  have h : strong ({⊤} : Set (Ideal R)) := by
    refine ⟨rfl, ?_⟩
    intro I J hs hc
    have hJI : J ≤ I := Submodule.colon_eq_top_iff_le.mp hc
    rwa [Ideal.add_eq_sup, sup_eq_left.mpr hJI] at hs
  exact ⟨h, (rules _).2.2 h⟩

/-- Even when there is only one ideal, it cannot be left out. -/
example : ¬strong (∅ : Set (Ideal R)) := fun h ↦ h.1
