/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SignPreservation

/-! Tests for stopping, forced removal and reuse in the sign-preservation game. -/

namespace SignPreservation.Tests

-- Follow the requested list, stopping early on an illegal move or at the end of the list.
-- The strategy must also be legal on histories it never actually reaches.
private def scripted {n s : ℕ} (original : Bool) (cells : List (Fin n)) :
    PointerStrategy n s original := by
  refine ⟨fun h => (cells[h.val.length]?).bind fun j =>
    if board h.val j = none ∧ (original = true → j ∉ h.val.map Round.cell)
    then some j else none, ?_⟩
  intro h j hj
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp hj
  split at ha
  · rename_i legal
    obtain rfl := Option.some.inj ha
    exact ⟨legal.1, fun orig r hr eq => legal.2 orig (List.mem_map.mpr ⟨r, hr, eq.symm⟩)⟩
  · contradiction

private def eraseAll {n s : ℕ} (original : Bool) (sign : Fin n → Bool) :
    LabelerStrategy n s original := ⟨fun h j => (eligible h.val j, sign j), by simp⟩

private def eraseNone {n s : ℕ} : LabelerStrategy n s false :=
  ⟨fun _ _ => (∅, true), by simp⟩

-- The first plus and the second minus both lose to later placements. The records are
-- plus at cell 0 and minus at cell 3. The four moves stop before the six-round limit.
private def originalPointer : PointerStrategy 4 6 true := scripted true [1, 2, 0, 3]
private def originalLabeler : LabelerStrategy 4 6 true := eraseAll true fun i => decide (i < 2)

example : (outcome originalPointer originalLabeler).val.length = 4 ∧
    payoff originalPointer originalLabeler = 2 := by decide +kernel

-- Optional non-removal leaves both pluses in the reuse game, versus one under full removal.
example : payoff (s := 2) (scripted false ([1, 0] : List (Fin 2))) eraseNone = 2 ∧
    payoff (s := 2) (scripted false ([1, 0] : List (Fin 2))) (eraseAll false fun _ => true) = 1 := by
  decide +kernel

-- A reused cell may finish with its original sign even though the original placement died.
private def reuseHistory := (outcome (s := 3) (scripted false ([1, 0, 1] : List (Fin 2)))
  (eraseAll false fun _ => true)).val

example : board reuseHistory 1 = some true ∧
    ¬ Preserved reuseHistory ⟨0, by decide⟩ := by
  unfold Preserved
  decide +kernel

-- If no rounds are allowed, every pair of (possibly mixed) strategies yields zero payoff.
example (n : ℕ) : opt n 0 = 0 := by
  obtain ⟨p, l, he, _, _⟩ := (signPreservation n 0).1
  rw [← he]; simp [expected, payoff, outcome, play, board]

end SignPreservation.Tests
