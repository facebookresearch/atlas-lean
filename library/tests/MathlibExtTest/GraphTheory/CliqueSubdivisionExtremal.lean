/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CliqueSubdivisionExtremal

/-! # Incidence and boundary tests for the subdivided clique -/

open SimpleGraph MathlibExt.GraphTheory.CliqueSubdivisionExtremalErdosProblem1021Wanted

-- A middle vertex sees its two endpoints and not the third branch.
private def middle : {p : Finset (Fin 3) // p.card = 2} := ⟨{0, 1}, by decide⟩

example : (cliqueSubdivision 3).Adj (.inl 0) (.inr middle) ∧
    (cliqueSubdivision 3).Adj (.inr middle) (.inl 1) ∧
    ¬ (cliqueSubdivision 3).Adj (.inl 2) (.inr middle) ∧
    ¬ (cliqueSubdivision 3).Adj (.inl 0) (.inl 1) := by
  simp [cliqueSubdivision, fromRel_adj, middle]

-- Test the least admissible k and the exact order of the existential and asymptotic quantifiers.
example : ∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (extremalNumber n (cliqueSubdivision 3) : ℝ))
    (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2 - c)) :=
  cliqueSubdivisionExtremalPowerSaving_holds 3 (by decide)
