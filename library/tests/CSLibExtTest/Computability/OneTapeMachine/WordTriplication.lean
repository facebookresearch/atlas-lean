/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.WordTriplication
meta import CSLibExt.Computability.OneTapeMachine.WordTriplication

open CSLibExt.Computability.OneTapeMachine

-- Include the blanks immediately before and after the result.
private def snapshot (w : List Bool) (t : ℕ) : ℕ × ℤ × List ℕ :=
  let c := run wordTriplicator w t
  (c.state.val, c.head, (List.range (3 * w.length + 2)).map fun i => (c.tape ((i : ℤ) - 1)).val)

#guard snapshot [] 1 == (1, 0, [0, 0])
#guard snapshot [true, false, false] 51 == (1, 0, [0, 2, 1, 1, 2, 1, 1, 2, 1, 1, 0])

-- Absorption lets us read the same entire tape any number of steps later.
example (w : List Bool) : ∃ t, ∀ k,
    run wordTriplicator w (k + t) = {initial wordTriplicator (w ++ w ++ w) with state := 1} := by
  obtain ⟨t, ht⟩ := wordTriplicator_correct w
  refine ⟨t, fun k => ?_⟩
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [Nat.succ_add, run, Function.iterate_succ_apply', ← run, ih, step_of_halted]
    exact Or.inl rfl
