/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.HalfLineAbsorption
import Mathlib.Tactic.NormNum

open MathlibExt.Probability.BirthDeathChain

-- From state two both moves must be down for absorption by the second step.
example (p : ℕ → ℝ) : hitZeroWithin p 2 2 = (1 - p 1) * (1 - p 0) := by
  simp [hitZeroWithin]

-- The deterministic up-walk never hits zero from a positive state.
example (t k : ℕ) : hitZeroWithin (fun _ => 1) t (k + 1) = 0 := by
  induction t generalizing k with
  | zero => simp [hitZeroWithin]
  | succ t ih => simp [hitZeroWithin, ih]
