/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.RootedOrientationCount
import Mathlib.Data.List.Permutation
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.RootedOrientation Polynomial

private def four : List (Fin 4) := [0, 1, 2, 3]

-- The four-cycle has three orientations at each fixed root; non-sorted vertex lists
-- and different topological witnesses must not inflate the count.
example : ∀ r, (enumerate (cycleGraph 4) four r).card = 3 := by decide +kernel
example : (enumerate (cycleGraph 4) [1, 3, 0, 2] 2).card = 3 := by decide +kernel
example {P : ℤ[X]} (h : Represents (cycleGraph 4) P) : P.coeff 1 = -3 := by
  rw [coefficient_by_enumeration (cycleGraph 4) four (by decide +kernel) (by decide +kernel) 0 h]
  decide +kernel
example : Nat.card {D // ∃ r, Rooted (cycleGraph 4) r D} = 12 := by
  rw [all_roots (cycleGraph 4) 0, ← enumerate_card (cycleGraph 4) four (by decide +kernel)
    (by decide +kernel), Nat.card_eq_fintype_card]; decide +kernel

-- Completeness needs the list of vertices, not merely a root. The edgeless directed
-- relation decoded from an empty list makes every vertex of K₄ a sink, so nothing passes.
example : (enumerate (completeGraph (Fin 4)) [] 0).card = 0 ∧
    (enumerate (completeGraph (Fin 4)) four 0).card = 6 := by decide +kernel

-- An acyclic orientation of a complete graph gives a strict total order. Here there are
-- 3! choices before the prescribed last vertex; the connected path has one inward orientation.
example : (enumerate (completeGraph (Fin 4)) four 0).card = 6 ∧
    (enumerate (pathGraph 4) four 1).card = 1 := by decide +kernel

-- Isolated vertices count as sinks: two of them forbid a unique sink, but the singleton
-- admits its empty orientation. The empty graph has a color-count polynomial but no root.
example : (enumerate (⊥ : SimpleGraph (Fin 2)) [0, 1] 0).card = 0 ∧
    (enumerate (⊥ : SimpleGraph (Fin 1)) [0] 0).card = 1 := by decide +kernel
example : ∃ P : ℤ[X], Represents (⊥ : SimpleGraph (Fin 0)) P := exists_representative _
