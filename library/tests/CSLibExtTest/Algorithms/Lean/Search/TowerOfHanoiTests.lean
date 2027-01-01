/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Search.TowerOfHanoi
import Mathlib.Tactic

/-! # Tests for the Tower of Hanoi

* With three disks and free moves, every plan from peg $0$ to peg $2$ has at least $7$ moves.
* With one disk and moves between adjacent pegs, the plan through the middle peg has $2$ moves, it
  is the only plan with $2$ moves, and it passes through all three configurations.
* With three disks and moves between adjacent pegs, the shortest plans from peg $0$ have $26$ moves
  to peg $2$ and $13$ moves to peg $1$.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace CSLibExtTest.Algorithms.Lean.TowerOfHanoi

open SimpleGraph Cslib.Algorithms.Lean.TowerOfHanoi

/-- With three disks and free moves, every plan from peg $0$ to peg $2$ has at least $7$ moves, and
exactly one has $7$. -/
example : (∀ w : (hanoiGraph 3).Walk (fun _ => 0) (fun _ => 2), 7 ≤ w.length) ∧
    ∃! w : (hanoiGraph 3).Walk (fun _ => 0) (fun _ => 2), w.length = 7 :=
  hanoi_shortest 3 (by decide)

-- The moves of one disk from peg 0 to peg 1 and from peg 1 to peg 2.
private lemma adj01 : (adjacentHanoiGraph 1).Adj (fun _ => 0) (fun _ => 1) := by
  refine ⟨0, by decide, by decide, fun e he => absurd (Subsingleton.elim e 0) he, fun e he => ?_⟩
  exact absurd he (Fin.not_lt_zero _)

private lemma adj12 : (adjacentHanoiGraph 1).Adj (fun _ => 1) (fun _ => 2) := by
  refine ⟨0, by decide, by decide, fun e he => absurd (Subsingleton.elim e 0) he, fun e he => ?_⟩
  exact absurd he (Fin.not_lt_zero _)

/-- With one disk and moves between adjacent pegs, the plan from peg $0$ to peg $2$ through peg $1$
has $2$ moves, it is the only plan with $2$ moves, and it passes through every configuration
exactly once. -/
example :
    let w : (adjacentHanoiGraph 1).Walk (fun _ => 0) (fun _ => 2) :=
      Walk.cons adj01 (Walk.cons adj12 Walk.nil)
    w.length = 2 ∧ (∀ w' : (adjacentHanoiGraph 1).Walk (fun _ => 0) (fun _ => 2),
      w'.length = 2 → w' = w) ∧ w.IsHamiltonian := by
  intro w
  have hw : w.length = 2 := rfl
  obtain ⟨-, w₀, -, huniq⟩ := adjacent_shortest 1
  exact ⟨hw, fun w' hw' => (huniq w' hw').trans (huniq w hw).symm,
    isHamiltonian_of_length_eq 1 w hw⟩

/-- With three disks and moves between adjacent pegs, every plan from peg $0$ has at least $26$
moves to peg $2$ and at least $13$ moves to peg $1$, and these numbers are attained. -/
example : (∀ w : (adjacentHanoiGraph 3).Walk (fun _ => 0) (fun _ => 2), 26 ≤ w.length) ∧
    (∃ w : (adjacentHanoiGraph 3).Walk (fun _ => 0) (fun _ => 2), w.length = 26) ∧
    (∀ w : (adjacentHanoiGraph 3).Walk (fun _ => 0) (fun _ => 1), 13 ≤ w.length) ∧
    ∃ w : (adjacentHanoiGraph 3).Walk (fun _ => 0) (fun _ => 1), w.length = 13 := by
  obtain ⟨h1, w, hw, -⟩ := adjacent_shortest 3
  obtain ⟨h2, w', hw', -⟩ := adjacent_shortest_middle 3
  exact ⟨h1, ⟨w, hw⟩, h2, ⟨w', hw'⟩⟩

end CSLibExtTest.Algorithms.Lean.TowerOfHanoi
