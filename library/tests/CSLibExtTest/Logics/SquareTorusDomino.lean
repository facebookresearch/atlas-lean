/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SquareTorusDomino
import Mathlib.Data.ZMod.Basic

/-! Tests for tilings of square tori: a one-piece system tiles every torus, a system with no
admissible horizontal pair tiles none, and a two-colour checkerboard tiles `ℤ_2 × ℤ_2` but not
`ℤ_1 × ℤ_1`, where each point is its own neighbour. -/

namespace Cslib.Logic.SquareTorusDomino.Tests

/-- With one piece and every pair admissible, the constant map tiles every square torus. -/
example (m : ℕ+) :
    IsSquareTorusTiling (fun _ _ : Unit => True) (fun _ _ => True) m (fun _ => ()) :=
  fun _ _ => ⟨trivial, trivial⟩

/-- With no admissible horizontal pair, no map tiles a square torus, which is never empty. -/
example (m : ℕ+) (t : ZMod m × ZMod m → Unit) :
    ¬ IsSquareTorusTiling (fun _ _ : Unit => False) (fun _ _ => True) m t :=
  fun h => (h 0 0).1

/-- The checkerboard colouring of `ℤ_2 × ℤ_2`. -/
private def checker (p : ZMod 2 × ZMod 2) : Bool := decide (p.1 + p.2 = 1)

/-- The checkerboard tiles `ℤ_2 × ℤ_2` when neighbours must differ in both directions;
the neighbours of the points with coordinate `1` wrap around to coordinate `0`. -/
example : IsSquareTorusTiling (fun a b : Bool => a ≠ b) (fun a b => a ≠ b) 2 checker := by
  unfold IsSquareTorusTiling checker
  decide

/-- On `ℤ_1 × ℤ_1` the only point is its own horizontal neighbour, so the same domino system
has no tiling there. -/
example (t : ZMod 1 × ZMod 1 → Bool) :
    ¬ IsSquareTorusTiling (fun a b : Bool => a ≠ b) (fun a b => a ≠ b) 1 t := by
  intro h
  have hself : ((0 : ZMod ((1 : ℕ+) : ℕ)) + 1, (0 : ZMod ((1 : ℕ+) : ℕ))) = (0, 0) := rfl
  exact (h 0 0).1 (congrArg t hself).symm

end Cslib.Logic.SquareTorusDomino.Tests
