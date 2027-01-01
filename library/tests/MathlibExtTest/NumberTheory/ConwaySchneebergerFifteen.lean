/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ConwaySchneebergerFifteen
import Mathlib.Algebra.Order.Star.Int

/-!
# Tests for the Conway–Schneeberger fifteen theorem

The sum of four squares is universal because it represents `1, …, 15`, and the form
`x² + 2 y² + 5 z² + 5 w²` represents `1, …, 14` but not `15`, so the bound `15` cannot be
lowered.
-/

@[expose] public section

namespace ConwaySchneebergerFifteenTest

open MathlibExt.NumberTheory.ConwaySchneebergerFifteenWanted.NumberTheory.ConwaySchneebergerFifteenProblem

/-- `x² + y² + z² + w²` represents every integer from `1` to `15`. -/
theorem sumFourSquares_represents :
    ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents (1 : Matrix (Fin 4) (Fin 4) ℤ) k := by
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact ⟨![1, 0, 0, 0], by decide⟩
  · exact ⟨![1, 1, 0, 0], by decide⟩
  · exact ⟨![1, 1, 1, 0], by decide⟩
  · exact ⟨![2, 0, 0, 0], by decide⟩
  · exact ⟨![2, 1, 0, 0], by decide⟩
  · exact ⟨![2, 1, 1, 0], by decide⟩
  · exact ⟨![2, 1, 1, 1], by decide⟩
  · exact ⟨![2, 2, 0, 0], by decide⟩
  · exact ⟨![3, 0, 0, 0], by decide⟩
  · exact ⟨![3, 1, 0, 0], by decide⟩
  · exact ⟨![3, 1, 1, 0], by decide⟩
  · exact ⟨![3, 1, 1, 1], by decide⟩
  · exact ⟨![3, 2, 0, 0], by decide⟩
  · exact ⟨![3, 2, 1, 0], by decide⟩
  · exact ⟨![3, 2, 1, 1], by decide⟩

/-- Lagrange's four-square theorem, from the fifteen theorem. -/
example : IsUniversal (1 : Matrix (Fin 4) (Fin 4) ℤ) :=
  (conway_schneeberger_fifteen 1 Matrix.PosDef.one).mpr sumFourSquares_represents

/-- The form `x² + 2 y² + 5 z² + 5 w²`. -/
def Q1255 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 5, 0; 0, 0, 0, 5]

theorem Q1255_represents : ∀ k ∈ Finset.Icc (1 : ℤ) 14, Represents Q1255 k := by
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · exact ⟨![1, 0, 0, 0], by decide⟩
  · exact ⟨![0, 1, 0, 0], by decide⟩
  · exact ⟨![1, 1, 0, 0], by decide⟩
  · exact ⟨![2, 0, 0, 0], by decide⟩
  · exact ⟨![0, 0, 1, 0], by decide⟩
  · exact ⟨![1, 0, 1, 0], by decide⟩
  · exact ⟨![0, 1, 1, 0], by decide⟩
  · exact ⟨![0, 2, 0, 0], by decide⟩
  · exact ⟨![3, 0, 0, 0], by decide⟩
  · exact ⟨![0, 0, 1, 1], by decide⟩
  · exact ⟨![3, 1, 0, 0], by decide⟩
  · exact ⟨![2, 2, 0, 0], by decide⟩
  · exact ⟨![0, 2, 1, 0], by decide⟩
  · exact ⟨![2, 0, 1, 1], by decide⟩

/-- `x² + 2 y² + 5 z² + 5 w²` does not represent `15`. -/
theorem Q1255_not_represents_fifteen : ¬ Represents Q1255 15 := by
  rintro ⟨x, hx⟩
  simp [evalQ, Q1255, Fin.sum_univ_four] at hx
  generalize x 0 = a at hx
  generalize x 1 = b at hx
  generalize x 2 = c at hx
  generalize x 3 = d at hx
  have ha : -3 ≤ a ∧ a ≤ 3 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd : -1 ≤ d ∧ d ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  obtain ⟨hc₁, hc₂⟩ := hc
  obtain ⟨hd₁, hd₂⟩ := hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> norm_num at hx

/-- The bound `15` is attained: representing `1, …, 14` does not make a positive definite form
universal. -/
example : (∀ k ∈ Finset.Icc (1 : ℤ) 14, Represents Q1255 k) ∧ ¬ IsUniversal Q1255 :=
  ⟨Q1255_represents, fun h => Q1255_not_represents_fifteen (h 15 (by norm_num))⟩

end ConwaySchneebergerFifteenTest
