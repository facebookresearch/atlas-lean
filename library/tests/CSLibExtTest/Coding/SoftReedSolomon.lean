/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SoftReedSolomon
import Mathlib.Algebra.Field.ZMod

/-! # Regression tests for nonuniform Reed–Solomon multiplicities -/

namespace Cslib.CodingTheory.GuruswamiSudanTests.Soft

open Polynomial GuruswamiSudan Finset

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3
private def α : Fin 2 → F := ![0, 1]
private def M (i : Fin 2) (b : F) : ℕ :=
  if i = 0 then (if b = 0 then 2 else if b = 1 then 1 else 0) else (if b = 1 then 2 else 0)

private lemma cost : ∑ i, ∑ b, (M i b + 1).choose 2 = 7 := by decide
private lemma squareCost : ∑ i, ∑ b, (M i b)^2 = 9 := by decide
private lemma score_X : ∑ i, M i ((X : F[X]).eval (α i)) = 4 := by simp only [eval_X]; decide
private lemma score_one : ∑ i, M i ((1 : F[X]).eval (α i)) = 3 := by simp only [eval_one]; decide

-- Two double points and one simple point require seven conditions. Total degree three
-- permits ten monomials. The interpolant is divisible by Y−X since the score of X is four.
example : ∃ Q : F[X][X], Q ≠ 0 ∧ WeightedDegLE 1 3 Q ∧
    HasRootMult Q 0 0 2 ∧ HasRootMult Q 0 1 1 ∧ HasRootMult Q 1 1 2 ∧ X - C X ∣ Q := by
  obtain ⟨Q, hQ, hd, hm, hfactor⟩ := exists_soft_interpolant (α := α) (by decide) M 1 3
    (by rw [cost]; decide)
  exact ⟨Q, hQ, hd, hm 0 0, hm 0 1, hm 1 1, hfactor X (by simp) (by rw [score_X]; decide)⟩

-- At k=2, X has score²=16>9, whereas 1 has score²=9 and is excluded. X² has good
-- evaluations at the two nodes, but is excluded because it exceeds the message degree bound.
example : ∃ L : Finset F[X], X ∈ L ∧ 1 ∉ L ∧ X^2 ∉ L := by
  obtain ⟨L, h, _⟩ := exists_soft_decision_list (α := α) (by decide) M (k := 2) (by decide)
  refine ⟨L, (h X).2 ⟨by rw [degree_X]; decide, by rw [squareCost, score_X]; decide⟩,
    fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have he := ((h 1).1 h1).2
    rw [squareCost, score_one] at he
    exact (by decide : ¬ ((2-1)*9 < 3^2)) he
  · have he := ((h (X^2)).1 h2).1
    rw [degree_X_pow] at he
    exact he.false

-- At k=1 the list is a subset of the three constants, including the positively scored constant 1.
example : ∃ L : Finset F[X], 1 ∈ L ∧ L.card ≤ 3 := by
  obtain ⟨L, h, hsize⟩ := exists_soft_decision_list (α := α) (by decide) M (k := 1) (by decide)
  exact ⟨L, (h 1).2 ⟨by simp, by rw [score_one]; simp⟩, by simpa [F, ZMod.card] using hsize⟩

end Cslib.CodingTheory.GuruswamiSudanTests.Soft
