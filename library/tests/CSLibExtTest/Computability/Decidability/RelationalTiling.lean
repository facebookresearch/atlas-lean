/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.RelationalTiling

open Cslib.Decidability Cslib.Decidability.WangTile

-- The horizontal edge matches color 1 and the reverse vertical edge matches color 2.
private abbrev tiles : Finset (WangTile ℕ) := {⟨0, 1, 2, 3⟩, ⟨2, 4, 5, 1⟩}

example : IsTilable tiles (Finset.insert_nonempty _ _)
    (fun a b : Bool => a = false ∧ b = true) (fun a b => a = true ∧ b = false) := by
  rw [isTilable_iff]
  let f : Bool → tiles
    | false => ⟨⟨0, 1, 2, 3⟩, by decide⟩
    | true => ⟨⟨2, 4, 5, 1⟩, by decide⟩
  refine ⟨f, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    rfl
  · rintro ⟨rfl, rfl⟩
    rfl

-- On a loop carrying both relations, a horizontal match alone is insufficient.
example : ¬ IsTilable {⟨1, 0, 2, 0⟩} (Finset.singleton_nonempty _)
    (fun _ _ : Unit => True) (fun _ _ => True) := by
  rw [isTilable_iff]
  rintro ⟨f, edges⟩
  have h := (edges () ()).2 trivial
  rw [Finset.mem_singleton.mp (f ()).property] at h
  exact absurd h (by decide)

-- Different horizontal and vertical colors work throughout the quadrant.
example : IsTilable {⟨2, 3, 2, 3⟩} (Finset.singleton_nonempty _)
    (fun p q : ℕ × ℕ => q = (p.1 + 1, p.2)) (fun p q => q = (p.1, p.2 + 1)) := by
  rw [isTilable_quadrant_iff]
  exact ⟨fun _ => ⟨⟨2, 3, 2, 3⟩, by decide⟩, fun _ _ => ⟨rfl, rfl⟩⟩

-- A one-point region has no internal edges, even for a tile with four different colors.
example :
    let R : Set (ℤ × ℤ) := {(0, 0)}
    letI : Nonempty R := ⟨⟨(0, 0), rfl⟩⟩
    IsTilable {⟨0, 1, 2, 3⟩} (Finset.singleton_nonempty _)
      (fun p q : R => q.val = p.val + (1, 0)) (fun p q => q.val = p.val + (0, 1)) := by
  intro R
  rw [isTilable_region_iff]
  refine ⟨fun _ => ⟨⟨0, 1, 2, 3⟩, by decide⟩, ?_⟩
  constructor <;> intro p q h <;>
    simp [show p.val = (0, 0) from p.property, show q.val = (0, 0) from q.property] at h
