/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ZielonkaSolver

/-!
# Concrete tests of Zielonka's recursive solver

Two self-loops test both maximal-priority parities and both opponent-region
branches with a nonempty first recursive arena. A position with two successors
tests how its owner determines the winning region. Each winning-region test
uses `Cslib.ZielonkaSolverWanted.zielonka_solver_wanted`.
-/

namespace CSLibExtTest.TheoryOfComputation.ZielonkaSolver

open Cslib.Games Cslib.ZielonkaSolverWanted

private def loops (high low : ℕ) : EncodedParityGame 2 where
  owner _ := false
  move v w := decide (v = w)
  priority v := if v = 0 then high else low

private theorem loops_serial (high low : ℕ) : ∀ v, ∃ w, (loops high low).move v w = true :=
  fun v => ⟨v, by simp [loops]⟩

example :
    (Finset.univ \ (loops 2 0).attractorIn false ((loops 2 0).maxPositionsIn Finset.univ)
      Finset.univ).Nonempty ∧
    (zielonkaSolve (loops 2 0) (Finset.univ \ (loops 2 0).attractorIn false
      ((loops 2 0).maxPositionsIn Finset.univ) Finset.univ)).2 = ∅ := by
  decide

example : zielonkaSolve (loops 2 0) Finset.univ = (Finset.univ, ∅) := by
  have h := zielonka_solver_wanted.2.2.1 (loops 2 0) Finset.univ (by decide)
  exact h.2.2.1 (by decide)

example :
    (Finset.univ \ (loops 3 1).attractorIn true ((loops 3 1).maxPositionsIn Finset.univ)
      Finset.univ).Nonempty ∧
    (zielonkaSolve (loops 3 1) (Finset.univ \ (loops 3 1).attractorIn true
      ((loops 3 1).maxPositionsIn Finset.univ) Finset.univ)).1 = ∅ := by
  decide

example : zielonkaSolve (loops 3 1) Finset.univ = (∅, Finset.univ) := by
  have h := zielonka_solver_wanted.2.2.1 (loops 3 1) Finset.univ (by decide)
  exact h.2.2.1 (by decide)

example :
    (Finset.univ \ (loops 2 1).attractorIn false ((loops 2 1).maxPositionsIn Finset.univ)
      Finset.univ).Nonempty ∧
    (zielonkaSolve (loops 2 1) (Finset.univ \ (loops 2 1).attractorIn false
      ((loops 2 1).maxPositionsIn Finset.univ) Finset.univ)).2 ≠ ∅ := by
  decide

example : zielonkaSolve (loops 2 1) Finset.univ = ({0}, {1}) := by
  have h := zielonka_solver_wanted.2.2.1 (loops 2 1) Finset.univ (by decide)
  have hr := h.2.2.2 (by decide)
  exact hr.trans (by decide)

example :
    (Finset.univ \ (loops 3 2).attractorIn true ((loops 3 2).maxPositionsIn Finset.univ)
      Finset.univ).Nonempty ∧
    (zielonkaSolve (loops 3 2) (Finset.univ \ (loops 3 2).attractorIn true
      ((loops 3 2).maxPositionsIn Finset.univ) Finset.univ)).1 ≠ ∅ := by
  decide

example : zielonkaSolve (loops 3 2) Finset.univ = ({1}, {0}) := by
  have h := zielonka_solver_wanted.2.2.1 (loops 3 2) Finset.univ (by decide)
  have hr := h.2.2.2 (by decide)
  exact hr.trans (by decide)

example :
    Finset.univ \ (loops 2 1).attractorIn false ((loops 2 1).maxPositionsIn Finset.univ)
      Finset.univ ⊂ Finset.univ ∧
    Finset.univ \ (loops 2 1).attractorIn true {1} Finset.univ ⊂ Finset.univ := by
  have h := zielonka_solver_wanted.2.2.1 (loops 2 1) Finset.univ (by decide)
  exact ⟨h.1, h.2.1 (by decide)⟩

example :
    Finset.univ \ (loops 3 2).attractorIn true ((loops 3 2).maxPositionsIn Finset.univ)
      Finset.univ ⊂ Finset.univ ∧
    Finset.univ \ (loops 3 2).attractorIn false {1} Finset.univ ⊂ Finset.univ := by
  have h := zielonka_solver_wanted.2.2.1 (loops 3 2) Finset.univ (by decide)
  exact ⟨h.1, h.2.1 (by decide)⟩

example (v : Fin 2) :
    v ∈ ((loops 2 0).toParityGame (loops_serial 2 0)).WinningRegion Player.even := by
  apply (zielonka_solver_wanted.2.2.2 (loops 2 0) (loops_serial 2 0) v).1.mp
  have hout : zielonkaSolve (loops 2 0) Finset.univ = (Finset.univ, ∅) := by decide
  simp [hout]

example (v : Fin 2) :
    v ∈ ((loops 3 1).toParityGame (loops_serial 3 1)).WinningRegion Player.odd := by
  apply (zielonka_solver_wanted.2.2.2 (loops 3 1) (loops_serial 3 1) v).2.mp
  have hout : zielonkaSolve (loops 3 1) Finset.univ = (∅, Finset.univ) := by decide
  simp [hout]

example (v : Fin 2) :
    (v ∈ ((loops 2 1).toParityGame (loops_serial 2 1)).WinningRegion Player.even ↔ v = 0) ∧
    (v ∈ ((loops 2 1).toParityGame (loops_serial 2 1)).WinningRegion Player.odd ↔ v = 1) := by
  have h := zielonka_solver_wanted.2.2.2 (loops 2 1) (loops_serial 2 1) v
  have hout : zielonkaSolve (loops 2 1) Finset.univ = ({0}, {1}) := by decide
  simpa [hout] using And.intro h.1.symm h.2.symm

example (v : Fin 2) :
    (v ∈ ((loops 3 2).toParityGame (loops_serial 3 2)).WinningRegion Player.even ↔ v = 1) ∧
    (v ∈ ((loops 3 2).toParityGame (loops_serial 3 2)).WinningRegion Player.odd ↔ v = 0) := by
  have h := zielonka_solver_wanted.2.2.2 (loops 3 2) (loops_serial 3 2) v
  have hout : zielonkaSolve (loops 3 2) Finset.univ = ({1}, {0}) := by decide
  simpa [hout] using And.intro h.1.symm h.2.symm

private def choiceGame (oddOwner : Bool) : EncodedParityGame 3 where
  owner v := if v = 0 then oddOwner else false
  move v w := if v = 0 then decide (w = 1 ∨ w = 2) else decide (v = w)
  priority v := if v = 1 then 2 else if v = 2 then 1 else 0

private theorem choice_serial (oddOwner : Bool) :
    ∀ v, ∃ w, (choiceGame oddOwner).move v w = true := by
  intro v
  by_cases hv : v = 0
  · exact ⟨1, by simp [choiceGame, hv]⟩
  · exact ⟨v, by simp [choiceGame, hv]⟩

example : zielonkaSolve (choiceGame false) Finset.univ = ({0, 1}, {2}) := by
  decide

example : zielonkaSolve (choiceGame true) Finset.univ = ({1}, {0, 2}) := by
  decide

example :
    0 ∈ ((choiceGame false).toParityGame (choice_serial false)).WinningRegion Player.even ∧
    0 ∈ ((choiceGame true).toParityGame (choice_serial true)).WinningRegion Player.odd := by
  constructor
  · exact (zielonka_solver_wanted.2.2.2 (choiceGame false) (choice_serial false) 0).1.mp (by decide)
  · exact (zielonka_solver_wanted.2.2.2 (choiceGame true) (choice_serial true) 0).2.mp (by decide)

example (U : Finset (Fin 3)) :
    (zielonkaSolve (choiceGame false) U).1 ⊆ U ∧ (zielonkaSolve (choiceGame false) U).2 ⊆ U :=
  zielonka_solver_wanted.1 (choiceGame false) U

example (U : Finset (Fin 3)) :
    (zielonkaSolve (choiceGame true) U).1 ∪ (zielonkaSolve (choiceGame true) U).2 = U ∧
    (zielonkaSolve (choiceGame true) U).1 ∩ (zielonkaSolve (choiceGame true) U).2 = ∅ :=
  zielonka_solver_wanted.2.1 (choiceGame true) U

end CSLibExtTest.TheoryOfComputation.ZielonkaSolver
