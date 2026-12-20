/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of rational feasibility, as distinct from rationality of the supplied real point. -/

namespace MathlibExtTest.Analysis.Convex.RationalLinearFeasibility

open MathlibExt.Analysis.Convex.LPBasic
open scoped Matrix

private def row : Matrix (Fin 1) (Fin 2) ℚ := fun _ _ => 1
private noncomputable def point : Fin 2 → ℝ := ![Real.sqrt 2, 2 - Real.sqrt 2]

-- `x₀ + x₁ = 2` has an irrational feasible point. Transfer yields a nonnegative rational
-- solution of the same system, not a rational representation of that particular point.
example : (∃ q : Fin 2 → ℚ, 0 ≤ q ∧ row *ᵥ q = fun _ => 2) ∧
    ¬ ∃ q : Fin 2 → ℚ, ∀ i, (q i : ℝ) = point i := by
  constructor
  · apply exists_rat_nonneg_mulVec_eq row (fun _ => 2) (x := point)
    · rw [Pi.le_def, Fin.forall_fin_two]
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      constructor
      · exact Real.sqrt_nonneg _
      · change 0 ≤ 2 - Real.sqrt 2
        nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
    · ext i
      simp [Matrix.mulVec, dotProduct, row, point, Fin.sum_univ_two]
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two.ne_rat (q 0) (hq 0).symm

-- With inequality data `-2x ≤ -1` and `2x ≤ 1`, every feasible point is exactly one half.
private def rows : Matrix (Fin 2) (Fin 1) ℚ := fun i _ => ![-2, 2] i
private def bounds : Fin 2 → ℚ := ![-1, 1]

example : ∃ q : Fin 1 → ℚ, 0 ≤ q ∧ rows *ᵥ q ≤ bounds ∧ q 0 = 1/2 := by
  have hx : 0 ≤ (fun _ : Fin 1 => (1/2 : ℝ)) := fun _ => by norm_num
  have hAx : rows.map ((↑) : ℚ → ℝ) *ᵥ (fun _ => 1/2) ≤ fun i => (bounds i : ℝ) := by
    rw [Pi.le_def, Fin.forall_fin_two]
    norm_num [rows, bounds, Matrix.mulVec, dotProduct, Matrix.map_apply]
  obtain ⟨q, hq, hAq⟩ := exists_rat_nonneg_mulVec_le rows bounds hx hAx
  refine ⟨q, hq, hAq, ?_⟩
  have hl := hAq 0
  have hu := hAq 1
  simp [rows, bounds, Matrix.mulVec, dotProduct] at hl hu
  linarith

end MathlibExtTest.Analysis.Convex.RationalLinearFeasibility
