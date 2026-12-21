/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.EntangledValue

/-! # Tests for entangled strategies and the entangled value -/

namespace CSLibExtTest.Complexity.PCP.EntangledValue

open Cslib.Complexity.PCP

-- The game on one question pair that accepts only the answers `true` and `true`.
private noncomputable def onlyTrue : TwoProverGame Unit Unit Bool Bool where
  questionLaw := PMF.pure ((), ())
  accept := fun _ _ a b => a && b

-- The measurement on a one-dimensional space that always answers `true`.
private noncomputable def alwaysTrue : POVM Bool (Fin 1) where
  mats b := if b then 1 else 0
  nonneg b := by
    cases b
    · exact le_rfl
    · exact zero_le_one
  normalized := by simp

-- A one-dimensional entangled strategy that always answers `true`.
private noncomputable def σ₁ : EntangledStrategy Unit Unit Bool Bool where
  dimA := 1
  dimB := 1
  state := Ket.basis (0, 0)
  alice _ := alwaysTrue
  bob _ := alwaysTrue

-- Answer probabilities are probabilities that sum to one.
example : 0 ≤ σ₁.answerProb () () true false := σ₁.answerProb_nonneg _ _ _ _
example : ∑ a, ∑ b, σ₁.answerProb () () a b = 1 := σ₁.sum_answerProb _ _

-- Winning probabilities are at most one and at most the entangled value.
example : onlyTrue.entangledWinProb σ₁ ≤ 1 := onlyTrue.entangledWinProb_le_one σ₁
example : onlyTrue.entangledWinProb σ₁ ≤ onlyTrue.entangledValue :=
  onlyTrue.entangledWinProb_le_entangledValue σ₁

-- The classical value is at most the entangled value.
example : onlyTrue.value ≤ onlyTrue.entangledValue := onlyTrue.value_le_entangledValue

-- A game that the deterministic answers `true` and `true` win with certainty has entangled
-- value one.
example : onlyTrue.entangledValue = 1 := by
  refine le_antisymm onlyTrue.entangledValue_le_one ?_
  have h : onlyTrue.successProb (fun _ => true, fun _ => true) = 1 := by
    rw [TwoProverGame.successProb_of_questionLaw_eq_pure _ _ ((), ()) rfl]
    rfl
  calc (1 : ℝ) = onlyTrue.successProb (fun _ => true, fun _ => true) := h.symm
    _ ≤ onlyTrue.value := onlyTrue.isGreatest_successProb.2 ⟨_, rfl⟩
    _ ≤ onlyTrue.entangledValue := onlyTrue.value_le_entangledValue

end CSLibExtTest.Complexity.PCP.EntangledValue
