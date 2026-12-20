/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.StochasticRegister
import Mathlib.Tactic.NormNum

/-! # Tests of local stochastic simulation and finite-precision sampling -/

open Cslib.Complexity.LocalRandom

-- Overwrite the coin at the same address as both gate operands; no independence of those
-- two operands may be assumed. The untouched second location remains available.
private def exampleGates : List (Gate 2) := [.fresh 0, .binary 0 0 0 Bool.xor]

example : ∃ cs : List (Channel 2), cs.length = 2 ∧ ∀ s,
    expectation cs (fun z => if z 0 then (1 : ℝ) else 0) s = 0 := by
  obtain ⟨cs, h, eval⟩ := gates_to_channels exampleGates
  refine ⟨cs, h, fun s => ?_⟩
  rw [eval]; simp [exampleGates, gateRun]

-- A joint dyadic outcome can have mass 3/8 even when conditionalizing its column would
-- introduce a non-dyadic probability.
example : fair 3 (fun r => if threshold 3 5 r && !(threshold 3 2 r) then 1 else 0) = 3 / 8 := by
  rw [dyadic_interval 3 2 5 (by decide) (by decide)]; norm_num

-- Rounding a rational probability 2/3 with four random bits uses ten tickets, not eleven.
example : rationalRow 2 4 (.mux 2 (.leaf false) (.leaf true)) =
    .mux 10 (.leaf false) (.leaf true) := rfl
