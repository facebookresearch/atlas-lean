/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.Automata.CoverTrace

/-! # Covering runs, including visits at the two prefix endpoints -/

open DFA.CoverTrace

private def remember : DFA Bool Bool := ⟨fun _ a => a, false, Set.univ⟩

example : [false] ∈ remember.accepts ∧ [false] ∉ covering remember := by
  constructor
  · trivial
  · rw [← (regular_and_size remember).1, DFA.mem_accepts]
    intro h; have := h.2 true; simp [DFA.eval,monitor,remember] at this

example : ∃! t, t ∈ annotated remember ∧ t.map (fun e => e.2.1) = [true] := by
  apply (projection remember [true]).2.mp
  rw [← (regular_and_size remember).1, DFA.mem_accepts]
  refine ⟨by trivial,fun q => ?_⟩; cases q <;> simp [DFA.eval,monitor,remember]

private def lone : DFA Bool Unit := ⟨fun _ _ => (), (), Set.univ⟩
example : [] ∈ covering lone := by
  refine ⟨by trivial,fun q => ⟨[],[],rfl,?_⟩⟩; cases q; rfl
