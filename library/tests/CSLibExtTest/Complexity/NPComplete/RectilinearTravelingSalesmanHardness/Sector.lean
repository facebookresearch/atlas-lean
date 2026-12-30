/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Sector
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Tests for the five-slot return permutations -/

open Equiv Equiv.Perm
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

-- A unary gate has two separate side cycles and one fixed center.
example : let p := gate (1 : Perm (Fin 1))
    p (0, 1) = (0, 0) ∧ p (0, 4) = (0, 3) ∧ p (0, 2) = (0, 2) := by decide

-- The final gap returns to the first arm.
example : wheels (finRotate 3) (2, 0) = (0, 4) ∧ wheels (finRotate 3) (0, 4) = (2, 0) := by
  decide

-- An inactive unary gate cannot give a full cycle.
example : ¬ (gate (1 : Perm (Fin 1))).IsCycleOn Set.univ := by
  intro h
  have ha := assignment_of_cycle (g := (1 : Perm (Fin 1))) (s := 1) (a := 1)
    (fun _ => .inl rfl) (fun _ => .inl rfl) (by simpa using h)
  obtain ⟨j, ⟨_, hj⟩, _⟩ := ha.2 0
  exact (by decide : (2 : Fin 5) ≠ 1) (congrArg Prod.snd hj)

-- The center can be open and a two-slot orbit still prevents a tour.
example : ¬ (wheels (1 : Perm (Fin 3)) * gate (finRotate 3)).IsCycleOn Set.univ := by
  intro h
  have hd : ∀ i, finRotate 3 (finRotate 3 i) = i ∨
      finRotate 3 (finRotate 3 (finRotate 3 i)) = i := by decide
  have ha := assignment_of_cycle (s := 1) hd (fun _ => .inr rfl) h
  have he : (0 : Fin 3) = 1 := (ha.2 0).unique ⟨.rfl, rfl⟩ ⟨⟨1, rfl⟩, rfl⟩
  exact (by decide : (0 : Fin 3) ≠ 1) he
