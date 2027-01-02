/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.LightsOut
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic

/-! # Tests for the Lights Out puzzle

* On the $3 \times 3$ grid, starting with every light on, pressing the corners and the center
  switches every light off.
* On the $5 \times 5$ grid, a nonzero pattern of presses changes nothing, and the pattern with a
  single light next to a corner cannot be switched off.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.Algorithms.Lean.LightsOut

open Cslib.Algorithms.Lean.LightsOut Matrix SimpleGraph

-- the `n × n` grid: the box product of two paths on `n` vertices
private abbrev grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  pathGraph n □ pathGraph n

-- adjacency in the grid is decidable
private instance (n : ℕ) : DecidableRel (grid n).Adj :=
  fun _ _ => decidable_of_iff' _ boxProd_adj

/-- On the $3 \times 3$ grid, starting with every light on, pressing the corners and the center
switches every light off. -/
example : [(0, 0), (0, 2), (1, 1), (2, 0), (2, 2)].foldl (grid 3).pressLight 1 = 0 := by
  decide

-- a nonzero pattern of presses of the `5 × 5` grid
private def quiet : Fin 5 × Fin 5 → ZMod 2 := fun a =>
  ![![0, 1, 1, 1, 0], ![1, 0, 1, 0, 1], ![1, 1, 0, 1, 1],
    ![1, 0, 1, 0, 1], ![0, 1, 1, 1, 0]] a.1 a.2

/-- On the $5 \times 5$ grid, a nonzero pattern of presses changes nothing, and the pattern with a
single light next to a corner cannot be switched off. -/
example : quiet ≠ 0 ∧ (grid 5).lightsMatrix *ᵥ quiet = 0 ∧
    ¬ (grid 5).LightsReachable (Pi.single (0, 1) 1) 0 := by
  have hq : (grid 5).lightsMatrix *ᵥ quiet = 0 := by decide
  refine ⟨fun h => by simpa [quiet] using congrFun h (0, 1), hq, ?_⟩
  rw [lightsReachable_zero_iff]
  intro h
  have := h quiet hq
  revert this
  decide

end CSLibExtTest.Algorithms.Lean.LightsOut
