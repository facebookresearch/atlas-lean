/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPCertificate
meta import MathlibExt.Analysis.Convex.RationalLPCertificate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum

/-!
# Course exercises: exact rational LP certificates (week 8)

Kernel replays of the week-8 exercises of the automated-mechanism-design course with the
existing checker. Each accepted input is turned into real optimality or a real one-sided bound
by the checker's theorems; each rejected input is rejected by evaluation.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.CourseExercisesLP

open MathlibExt.Analysis.Convex.RationalLPCertificate

/-- Exercise 8.1 data: maximize `x₁ + x₂` s.t. `x₁ + 2x₂ ≤ 4`, `3x₁ + x₂ ≤ 6`, `x ≥ 0`. -/
def A81 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 1]
def b81 : Fin 2 → ℚ := ![4, 6]
def c81 : Fin 2 → ℚ := ![1, 1]
def x81 : Fin 2 → ℚ := ![8 / 5, 6 / 5]
def y81 : Fin 2 → ℚ := ![2 / 5, 1 / 5]

/-- **Exercise 8.1.** The primal `(8/5, 6/5)` and dual `(2/5, 1/5)` are accepted at gap `0`. -/
theorem ex8_1_accepted : checksLPGap 2 2 A81 b81 c81 x81 y81 0 = true := by decide +kernel

-- Exercise 8.1, real optimality over every real feasible point: `ex8_1_optimal` (end of file).
-- It is derived from the accepted certificate `ex8_1_accepted` by `optimal_of_checks_zero`.

/-- **Exercise 8.2.** A feasible but suboptimal primal `(1, 1)`: accepted at gap `4/5`. -/
theorem ex8_2_accepted_gap : checksLPGap 2 2 A81 b81 c81 ![1, 1] y81 (4 / 5) = true := by
  decide +kernel

/-- **Exercise 8.2.** The same pair is rejected at gap `0`. -/
theorem ex8_2_rejected_zero : checksLPGap 2 2 A81 b81 c81 ![1, 1] y81 0 = false := by
  decide +kernel

/-- **Exercise 8.2, real bound.** The gap-`4/5` certificate bounds every real competitor. -/
example := real_feasible_and_gap_le_of_checks 2 2 A81 b81 c81 ![1, 1] y81 (4 / 5)
  ex8_2_accepted_gap

/-- Exercise 8.3 data: maximize `x` s.t. `x ≤ 1`, `x ≤ 3`. -/
def A83 : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]

/-- **Exercise 8.3.** The dual `(2, -1)` covers the objective column and has value `-1`, below
the feasible primal value `1`; the checker rejects it (here with a generous gap budget). -/
theorem ex8_3_negative_dual :
    (∀ i, (![1] : Fin 1 → ℚ) i ≤ (Matrix.mulVec (Matrix.transpose A83) ![2, -1]) i) ∧
      dotProduct (![1, 3] : Fin 2 → ℚ) ![2, -1] = -1 ∧
      checksLPGap 2 1 A83 ![1, 3] ![1] ![1] ![2, -1] 10 = false := by
  decide +kernel

/-- **Exercise 8.4(b).** The primal `(-1, 0)` satisfies both rows but is rejected (`x ≥ 0`). -/
theorem ex8_4b_malformed :
    (∀ j, (Matrix.mulVec A81 ![-1, 0]) j ≤ b81 j) ∧
      checksLPGap 2 2 A81 b81 c81 ![-1, 0] y81 100 = false := by
  decide +kernel

/-- **Exercise 8.4(a).** With the objective sign reversed the checker certifies the optimum of
`max -x₁ - x₂`, namely the origin: it certifies the program it is given. -/
theorem ex8_4a_reversed : checksLPGap 2 2 A81 b81 ![-1, -1] ![0, 0] ![0, 0] 0 = true := by
  decide +kernel

/-- Independent problem of week 8: an equality written as two rows. -/
def A8I : Matrix (Fin 3) (Fin 2) ℚ := !![1, 1; -1, -1; 1, 0]

/-- **Week 8 independent problem.** `(3/4, 1/4)` with dual `(1, 0, 1)` at gap `0`. -/
theorem ex8_indep_accepted :
    checksLPGap 3 2 A8I ![1, -1, 3 / 4] ![2, 1] ![3 / 4, 1 / 4] ![1, 0, 1] 0 = true := by
  decide +kernel

/-- **Exercise 8.1, real optimality.** The accepted certificate `ex8_1_accepted` makes
`(8/5, 6/5)` optimal among all real feasible points: it is feasible over `ℝ` with value `14/5`,
and every real `x' ≥ 0` with `x'₁ + 2x'₂ ≤ 4` and `3x'₁ + x'₂ ≤ 6` has `x'₁ + x'₂ ≤ 14/5`.
Competitors may have irrational coordinates. -/
theorem ex8_1_optimal :
    ((0 : ℝ) ≤ 8 / 5 ∧ (0 : ℝ) ≤ 6 / 5 ∧ (8 / 5 : ℝ) + 2 * (6 / 5) ≤ 4 ∧
        3 * (8 / 5 : ℝ) + 6 / 5 ≤ 6 ∧ (8 / 5 : ℝ) + 6 / 5 = 14 / 5) ∧
      ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → x₁ + 2 * x₂ ≤ 4 → 3 * x₁ + x₂ ≤ 6 →
        x₁ + x₂ ≤ 14 / 5 := by
  refine ⟨by norm_num, fun x₁ x₂ h₁ h₂ hc₁ hc₂ => ?_⟩
  obtain ⟨-, -, hopt, -⟩ := optimal_of_checks_zero 2 2 A81 b81 c81 x81 y81 ex8_1_accepted
  have h := hopt ![x₁, x₂] (fun i => by fin_cases i <;> simpa) (fun j => by
    fin_cases j <;> simpa [A81, b81, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  norm_num [c81, x81, dotProduct, Fin.sum_univ_two] at h
  exact h

/-- **Exercise 8.4(a), rejection.** For the reversed objective `(-1, -1)` the checker rejects the
certificate of Exercise 8.1: the dual `(2/5, 1/5)` still covers the reversed objective column,
but the duality gap is `b·y - c·x = 14/5 + 14/5 = 28/5`, not `0`. With `ex8_4a_reversed`: the
checker certifies the program it is given, not the one intended. -/
theorem ex8_4a_rejects_intended :
    (∀ i, (![-1, -1] : Fin 2 → ℚ) i ≤ (Matrix.mulVec (Matrix.transpose A81) y81) i) ∧
      dotProduct b81 y81 - dotProduct ![-1, -1] x81 = 28 / 5 ∧
      checksLPGap 2 2 A81 b81 ![-1, -1] x81 y81 0 = false := by
  decide +kernel

end MathlibExtTest.Analysis.Convex.CourseExercisesLP
