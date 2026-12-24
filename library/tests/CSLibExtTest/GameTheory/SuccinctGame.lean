/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.SuccinctGame
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! # Tests for succinct game representations -/

open MathlibExt.GameTheory MetaMathlibExt.ComplexityTheory
open Cslib.Complexity (isPolyTime_const)

-- A nonempty input language, unequal strategy counts and a negative integer payoff.
private def sample : SuccinctGame where
  I := fun _ ↦ true
  inP := isPolyTime_const true
  T := fun _ ↦ ⟨2, fun i ↦ i.val + 2⟩
  players := fun _ ↦ le_rfl
  strategies := fun _ i ↦ Nat.le_add_left 2 i.val
  U := fun _ _ _ ↦ -7
  typePoly := ⟨fun _ ↦ (2, [2, 3]), isPolyTime_const _, fun _ ↦ rfl⟩
  utilityPoly := ⟨fun _ ↦ -7, isPolyTime_const _, fun _ _ _ ↦ rfl⟩

-- At the last strategy of each player the default game embeds the signed payoff exactly.
example : (sample.game ⟨[], rfl⟩).val.payoff ⟨1, by decide⟩
    (fun i ↦ ⟨i.val + 1, Nat.lt_succ_self _⟩) = ((-7 : ℤ) : ℝ) := rfl

-- The external query uses labels 1, …, n and lists strategies in player order.
example (G : SuccinctGame) :
    ∃ A : List Bool × ℕ × List ℕ → ℤ, IsPolyTime A ∧
      ∀ z p s, (G.game z).val.payoff p s =
        (A (z.val, p.val + 1, List.ofFn fun i ↦ (s i).val + 1) : ℝ) := by
  obtain ⟨A, hA, hU⟩ := G.utilityPoly
  exact ⟨A, hA, fun z p s ↦ by rw [(G.game z).property, hU]⟩
