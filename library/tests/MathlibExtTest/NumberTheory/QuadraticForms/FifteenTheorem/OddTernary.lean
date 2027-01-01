/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.OddTernary.TwoClassGenus
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.ElementaryTernary
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Interface

/-!
# Tests for the ternary representation theorems of the fifteen theorem proof

Concrete instances of the representation theorems for the ternary forms of `TernaryFacts`, of the
genus theorem `genus_7`, and the bundling into `TernaryFacts`.
-/

@[expose] public section

namespace FifteenTheoremTernaryTest

open MathlibExt.NumberTheory.FifteenTheorem

/-- `x² + y² + 3 z²` represents `22`, which is not of the form `9 ^ a (9 b + 6)`. -/
example : Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 3]]) 22 :=
  reps_113 22 (by norm_num) (not_inExc_of_mod (by decide) (by decide))

/-- `x² + 2 y² - 2 y z + 5 z²` represents `30`. -/
example : Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 5]]) 30 :=
  reps_1_25 30 (by norm_num) (not_inExc_of_mod (by decide) (by decide))

/-- `x² + 2 y² + 2 z²` represents `13`. -/
example : Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 2]]) 13 :=
  reps_122 13 (by norm_num) (not_inExc_of_mod (by decide) (by decide))

/-- `3` is represented by `x² + 2 y² + 2 y z + 4 z²` or by `x² + y² + 7 z²`. -/
example : Represents (ofList 3 [[1, 0, 0], [0, 2, 1], [0, 1, 4]]) 3 ∨
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 7]]) 3 :=
  genus_7 3 (by norm_num) (not_inExc_of_mod (by decide) (by decide))

/-- The eleven ternary representation theorems the certificates use. -/
example : TernaryFacts :=
  ⟨reps_111, reps_112, reps_122, reps_124, reps_113, reps_123, reps_125, reps_126, reps_1_23,
    reps_1_25, reps_1_26⟩

/-- `x² + y² + z²` misses `7`, which lies in its exceptional set. -/
example : ¬ Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) 7 := by
  rintro ⟨x, hx⟩
  rw [evalQ_diag3] at hx
  generalize x 0 = a at hx
  generalize x 1 = b at hx
  generalize x 2 = c at hx
  have ha : -2 ≤ a ∧ a ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc : -2 ≤ c ∧ c ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  obtain ⟨hc₁, hc₂⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at hx

end FifteenTheoremTernaryTest
