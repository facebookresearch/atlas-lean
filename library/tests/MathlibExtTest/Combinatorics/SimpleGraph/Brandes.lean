/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.Brandes
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

open SimpleGraph SimpleGraph.Brandes

-- Three shortest paths from 0 to 5. Two reach it via 3 and one via 4; 6 is isolated.
private def arc (x y : Fin 7) := (x = 0 ∧ (y = 1 ∨ y = 2)) ∨
  (x = 1 ∧ (y = 3 ∨ y = 4)) ∨ (x = 2 ∧ y = 3) ∨ ((x = 3 ∨ x = 4) ∧ y = 5)
private instance : DecidableRel arc := fun x y => inferInstanceAs (Decidable
  ((x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 3 ∨ y = 4)) ∨
    (x = 2 ∧ y = 3) ∨ ((x = 3 ∨ x = 4) ∧ y = 5)))
private abbrev net := fromRel arc
private instance : DecidableRel net.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (arc x y ∨ arc y x)))
private def vs : List (Fin 7) := [6, 0, 3, 1, 5, 4, 2]
private def ranks : Fin 7 → ℕ := ![0, 1, 1, 2, 2, 3, 0]
private def counts : Fin 7 → ℕ := ![1, 1, 1, 2, 1, 3, 0]

example : ∀ t, ((breadth net vs 0 7).2.lookup t).getD 0 = ranks t := by decide +kernel
example : ∀ t, ((forward net vs 0 ranks 3).lookup t).getD 0 = counts t := by decide +kernel
example : ((backward net vs ranks counts 7).lookup 3 = some (2/3) ∧
    (backward net vs ranks counts 7).lookup 4 = some (1/3) ∧
    (backward net vs ranks counts 7).lookup 1 = some (13/6) ∧
    (backward net vs ranks counts 7).lookup 0 = some 5 ∧
    (backward net vs ranks counts 7).lookup 6 = some 0) := by decide +kernel

-- In this deliberately non-sorted storage order, the isolated vertex still has score zero.
example : (allScores net vs).map Prod.snd = [0, 5/6, 10/3, 10/3, 5/6, 5/6, 5/6] := by
  decide +kernel

-- The diamond has two shortest paths between opposite vertices. Each unordered pair of
-- other endpoints contributes only once, so each vertex has score one half, not one.
private def four : List (Fin 4) := [0, 1, 2, 3]
example : (allScores (cycleGraph 4) four).map Prod.snd = [1/2, 1/2, 1/2, 1/2] := by decide +kernel
example : (cycleGraph 4).betweennessCentrality 0 = 1/2 := by
  rw [← evaluate_spec (cycleGraph 4) four (by decide +kernel) 0]; decide +kernel
example : (allScores (pathGraph 3) [0, 1, 2]).map Prod.snd = [0, 1, 0] := by decide +kernel
