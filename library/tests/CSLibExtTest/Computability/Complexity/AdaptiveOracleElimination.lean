/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.AdaptiveOracleElimination

open ComplexityTheory.AdaptiveOracle Function

private def twice : Code := .seq (.query false true) (.query true false)
private def reply (w : List Bool) := w.headD false

-- Skip is an ordinary one-step decider for the head bit of its argument.
private theorem head_decider : Decider .skip reply 1 := by
  refine ⟨trivial, fun w ↦ ⟨input w, 1, .skip _, rfl, ?_⟩⟩
  simp

-- The first true answer is pushed to the other stack; that changed word, not the initial
-- input, is then queried. Both stacks are observed, not just the output bit.
private def start := input [true, false]
private def middle := update start true [true]
private def finish := update middle false [true, true, false]

private theorem oracle_run : Runs reply twice start finish 2 2 := by
  exact Runs.seq (Runs.query (O := reply) start false true) (Runs.query middle true false)

-- One call copies two bits into a fresh frame and must preserve the two-bit caller.
-- The next copies one bit and must preserve the three-bit intermediate caller. The two
-- ordinary subprogram runs together cost twenty steps and issue no oracle requests.
private theorem ordinary_twice : Runs (fun _ ↦ false) (Code.inline .skip twice) start finish 20 0 := by
  have h₁ : Runs (fun _ ↦ false) (.call false true .skip) start middle 10 0 :=
    Runs.call start false true (Runs.skip _)
  have h₂ : Runs (fun _ ↦ false) (.call true false .skip) middle finish 10 0 :=
    Runs.call middle true false (Runs.skip _)
  exact Runs.seq h₁ h₂

example : ∃ a, Runs (fun _ ↦ false) (Code.inline .skip twice) start finish a 0 ∧ a = 20 := by
  obtain ⟨_, a, h, _⟩ := inline_run head_decider oracle_run
  exact ⟨a, h, (h.deterministic ordinary_twice).2.1⟩

-- Local subprogram syntax is inspected recursively; an oracle cannot be hidden inside it.
example : ¬(Code.call false true (.query true false)).Ordinary := id
