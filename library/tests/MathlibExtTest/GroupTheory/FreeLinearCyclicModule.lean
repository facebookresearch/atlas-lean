/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeLinearCyclicModule

open FreeLinearAction

/-- The difference equation has a unique solution even for a proper power, not just for the
primitive generator used to build the action. -/
example : ∃ A : FreeGroup (Fin 4) →* (V ≃ₗ[K] V),
    ∀ v : V, ∃! x, A (FreeGroup.of 0 ^ 2) x - x = v := by
  obtain ⟨A, h, _⟩ := exists_action
  have hn : (FreeGroup.of (0 : Fin 4)) ^ 2 ≠ 1 := by
    intro he
    have := congrArg FreeGroup.toWord he
    rw [FreeGroup.toWord_of_pow, FreeGroup.toWord_one] at this
    contradiction
  exact ⟨A, (h _ hn).existsUnique⟩
