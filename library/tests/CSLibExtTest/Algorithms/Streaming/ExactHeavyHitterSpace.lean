/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Streaming.ExactHeavyHitterSpace

open Cslib.Algorithms.Streaming

namespace CSLibExtTest.Algorithms.Streaming.ExactHeavyHitterSpace

-- A tie must produce an empty report; appending a single insertion to that very state
-- makes the repeated item the unique majority. The four-item universe requires four states.
example {State : Type*} [Fintype State] (init : State) (step : State → Fin 2 × Bool → State)
    (report : State → Finset (Fin 2 × Bool))
    (h : ∀ (s : List (Fin 2 × Bool)), s.length < 2 * 2 → ∀ a : Fin 2 × Bool,
      a ∈ report (s.foldl step init) ↔ s.length < 2 * s.count a) :
    let a : Fin 2 × Bool := (0, true)
    let b : Fin 2 × Bool := (1, true)
    let tie := [a, b].foldl step init
    4 ≤ Fintype.card State ∧ report tie = ∅ ∧ report (step tie a) = {a} := by
  intro a b tie
  refine ⟨two_pow_le_card_of_exact_majority (m := 2) (by decide) init step report h, ?_, ?_⟩
  · apply Finset.ext
    intro x
    change x ∈ report ([a, b].foldl step init) ↔ _
    rw [h _ (by decide)]
    revert x
    decide
  · apply Finset.ext
    intro x
    change x ∈ report ([a, b, a].foldl step init) ↔ _
    rw [h _ (by decide)]
    revert x
    decide

end CSLibExtTest.Algorithms.Streaming.ExactHeavyHitterSpace
