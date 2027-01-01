/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.SeveralIndependentKeys

/-!
# Checks for the RAM model of independent PRF keys
-/

namespace Cslib.Crypto.SeveralIndependentKeys.Tests

open Cslib.Crypto.Framework

-- The empty program falls off the end without consuming time or randomness.
example (n Q b k : ℕ) : RunsWithin [] n Q b k 0 0 := by
  intro coins oracle
  refine ⟨initial n Q b k, ?_, le_rfl⟩
  rw [execute]
  rfl

-- A first step needs fuel, even if no oracle is used.
example : execute [.coin 4] 1 1 1 [true] 0 (initial 0 1 1 1) = .pure none := by
  rw [execute]
  rfl

-- Each coin read counts against the tape bound.
example : ¬ RunsWithin [.coin 4] 0 1 1 1 0 1 := by
  intro h
  obtain ⟨c, hc, hp⟩ := h (fun _ => false) (fun _ _ => false)
  have step : execute [.coin 4] 1 1 1 (List.ofFn (fun _ : Fin 0 => false)) 1 (initial 0 1 1 1) =
      .pure (some (localStep (.coin 4) [] (initial 0 1 1 1))) := by
    rw [execute]
    rfl
  rw [step, OracleComp.run, Option.some.injEq] at hc
  subst c
  exact Nat.not_succ_le_zero _ hp

-- Register 3 holds the number of instances and so is out of range as a query index.
example : execute [.query 3 4 4] 1 1 1 [] 1 (initial 0 1 1 1) = .pure none := by
  rw [execute]
  rfl

-- Index zero is valid. The answer written into the active bank determines acceptance.
example (v : Bool) :
    (singleTree (denote [.query 4 4 4] 0 1 1 1 0 1 (fun _ => false))).run (fun _ _ => v) = v := by
  unfold denote
  rw [execute]
  rfl

-- An evaluator using the empty program returns the key directly from its fresh workspace.
example (n b k : ℕ) : EvaluatesWithin [] n b k 0 (fun key _ => key) := by
  intro key input
  rw [execute]
  refine ⟨_, rfl, rfl, ?_⟩
  funext j
  simp [initial, readBlock, writeBlock, j.isLt, not_le.mpr j.isLt]

end Cslib.Crypto.SeveralIndependentKeys.Tests
