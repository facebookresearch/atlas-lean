/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellThreeSolutionsIff

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

namespace MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellThreeSolutionsIff

-- `37² + 3 = 4 · 7³`.
example : 3 ≤ 3 ∧ 1 ≤ 37 ∧ 1 ≤ 7 ∧ Nat.Coprime 37 7 ∧ 37 ^ 2 + 3 = 4 * 7 ^ 3 :=
  (lebesgue_nagell_three_solutions_iff 3 37 7).mpr ⟨le_rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

-- `x = y = 1` is a solution for every exponent `n ≥ 3`.
example : 3 ≤ 10 ∧ 1 ≤ 1 ∧ 1 ≤ 1 ∧ Nat.Coprime 1 1 ∧ 1 ^ 2 + 3 = 4 * 1 ^ 10 :=
  (lebesgue_nagell_three_solutions_iff 10 1 1).mpr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩

-- `(37, 7)` is a solution only for the exponent `3`.
example : ¬ (3 ≤ 6 ∧ 1 ≤ 37 ∧ 1 ≤ 7 ∧ Nat.Coprime 37 7 ∧ 37 ^ 2 + 3 = 4 * 7 ^ 6) := by
  rw [lebesgue_nagell_three_solutions_iff]
  decide

-- There is no solution with `y = 13` and `n = 3`.
example (x : ℕ) : ¬ (3 ≤ 3 ∧ 1 ≤ x ∧ 1 ≤ 13 ∧ Nat.Coprime x 13 ∧ x ^ 2 + 3 = 4 * 13 ^ 3) := by
  rw [lebesgue_nagell_three_solutions_iff]
  omega

end MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellThreeSolutionsIff
