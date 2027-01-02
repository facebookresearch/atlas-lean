/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellSevenSolutionsIff

namespace MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellSevenSolutionsIff

open MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

example : 3 ≤ 3 ∧ 1 ≤ 5 ∧ 1 ≤ 2 ∧ Nat.Coprime 5 2 ∧ 5 ^ 2 + 7 = 4 * 2 ^ 3 :=
  (lebesgue_nagell_seven_solutions_iff 3 5 2).mpr
    (Or.inl ⟨rfl, rfl, rfl⟩)

example : 3 ≤ 5 ∧ 1 ≤ 11 ∧ 1 ≤ 2 ∧ Nat.Coprime 11 2 ∧ 11 ^ 2 + 7 = 4 * 2 ^ 5 :=
  (lebesgue_nagell_seven_solutions_iff 5 11 2).mpr
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

example : 3 ≤ 13 ∧ 1 ≤ 181 ∧ 1 ≤ 2 ∧ Nat.Coprime 181 2 ∧ 181 ^ 2 + 7 = 4 * 2 ^ 13 :=
  (lebesgue_nagell_seven_solutions_iff 13 181 2).mpr
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

example (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : Nat.Coprime x y) :
    x ^ 2 + 7 ≠ 4 * y ^ 289 := by
  intro h
  rcases (lebesgue_nagell_seven_solutions_iff 289 x y).mp
    ⟨by decide, hx, hy, hc, h⟩ with h | h | h <;> omega

example (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hc : Nat.Coprime x y) :
    x ^ 2 + 7 ≠ 4 * y ^ 17 := by
  intro h
  rcases (lebesgue_nagell_seven_solutions_iff 17 x y).mp
    ⟨by decide, hx, hy, hc, h⟩ with h | h | h <;> omega

end MathlibExtTest.NumberTheory.Recurrences.SylvesterSequenceLebesgueNagellSevenSolutionsIff
