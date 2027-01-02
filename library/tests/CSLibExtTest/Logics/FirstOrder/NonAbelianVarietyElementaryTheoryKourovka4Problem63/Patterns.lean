/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Patterns

open Cslib.GroupInterpretation

variable {B : Type} [Group B] (c : Coeff B)

example (f : ℤ →+ (Unit → ℤ)) (hf : f 1 () = 1) :
    Overlap (c.realize f 1) (c.realize f 1) := by
  rw [Coeff.overlap_iff (c.tracks_realize f 1) (c.tracks_realize f 1)]
  exact ⟨(), by simpa [hf] using c.active, by simpa [hf] using c.active⟩

example (x : c.power (0 : ℤ →+ (ℕ → ℤ))) : ¬ Overlap x x := by
  obtain ⟨p, hp⟩ := x.property
  rw [Coeff.overlap_iff hp hp]
  simp
