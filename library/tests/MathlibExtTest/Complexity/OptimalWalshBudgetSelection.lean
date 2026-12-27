/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OptimalWalshBudgetSelection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (A : Finset (Finset (Fin n))) (S T : Finset (Fin n))
    (hs : S∈A) (ht : T∉A) (lt : |boolFourierCoeff n f S| < |boolFourierCoeff n f T|) :
    ¬ ∀ B : Finset (Finset (Fin n)), B.card=A.card →
      (∑ R∈B,boolFourierCoeff n f R^2) ≤ ∑ R∈A,boolFourierCoeff n f R^2 := by
  intro top
  have h := (optimal_walsh_budget_selection f A.card A.card_le_univ).2.1 A rfl
  exact lt.not_ge (h.mp ⟨rfl,top⟩ S hs T ht)
