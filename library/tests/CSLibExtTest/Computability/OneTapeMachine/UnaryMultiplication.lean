/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.UnaryMultiplication
meta import CSLibExt.Computability.OneTapeMachine.UnaryMultiplication

open CSLibExt.Computability.OneTapeMachine

private def result (n m : ℕ) : ℕ × ℤ × List ℕ :=
  let w := List.replicate n true ++ false :: List.replicate m true
  let c := run unaryMultiplier w 512
  (c.state.val, c.head, (List.range 10).map fun i => (c.tape ((i : ℤ) - 1)).val)

-- Inspect cells -1 through 8, not just the nonblank portion of the output.
#guard result 2 3 == (1, 0, [0, 2, 2, 2, 2, 2, 2, 0, 0, 0])
#guard result 0 3 == (1, 0, List.replicate 10 0)
#guard result 3 0 == (1, 0, List.replicate 10 0)
#guard result 0 0 == (1, 0, List.replicate 10 0)

example (m : ℕ) : ∃ t, run unaryMultiplier (false :: List.replicate m true) t =
    {initial unaryMultiplier [] with state := 1} := by
  simpa using unaryMultiplier_correct 0 m
