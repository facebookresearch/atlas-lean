/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.LinearProgramming.OneVariableBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The sign rule on small one-variable box programs: exact rational choices for a positive,
a negative and a zero coefficient; optimal solutions of `boxLP` for positive and negative
coefficients; the boundary cases `c = 0` (every feasible point is optimal) and `u = 0` (the only
feasible point is optimal); the wrong endpoint fails for a positive coefficient; and a negative
upper bound makes the program infeasible. -/

@[expose] public section

open Set MathlibExt.Geometry.LinearProgramming.OneVariableBox
  MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry

namespace MathlibExtTest.Geometry.LinearProgramming.OneVariableBox

/-- Exact rational choices of the sign rule. -/
theorem boxArgmax_rat : boxArgmax (3 : ℚ) 5 = 5 ∧ boxArgmax (-2 : ℚ) 5 = 0 ∧
    boxArgmax (0 : ℚ) 5 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [boxArgmax]

/-- Warm-up: `x = 5` solves `maximise 3x subject to 0 ≤ x ≤ 5`, with value `15`. -/
theorem warmup :
    ![(5 : ℝ)] ∈ (boxLP 3 5).feasible ∧
      IsMaxOn (boxLP 3 5).objective (boxLP 3 5).feasible ![5] ∧
      (boxLP 3 5).objective ![5] = 15 := by
  have h := isMaxOn_boxLP 3 (u := 5) (by norm_num)
  rw [boxArgmax_of_nonneg (by norm_num)] at h
  exact ⟨h.1, h.2, by rw [objective_boxLP]; norm_num⟩

/-- Transfer: `x = 0` solves `maximise -2x subject to 0 ≤ x ≤ 5`. -/
theorem transfer : IsMaxOn (boxLP (-2) 5).objective (boxLP (-2) 5).feasible ![0] := by
  have h := isMaxOn_boxLP (-2) (u := 5) (by norm_num)
  rw [boxArgmax_of_neg (by norm_num)] at h
  exact h.2

/-- Boundary `c = 0`: the interior point `x = 2` is optimal on `[0, 5]`. -/
theorem zero_coefficient : IsMaxOn (fun x : ℝ => 0 * x) (Icc 0 5) 2 :=
  (isMaxOn_Icc_iff (by norm_num)).2
    ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩

/-- Boundary `u = 0`: the box is the single point `0`, which is optimal for every coefficient. -/
theorem zero_upper_bound (c : ℝ) : IsMaxOn (fun x : ℝ => c * x) (Icc 0 0) 0 :=
  (isMaxOn_Icc_iff (by norm_num)).2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- Negative control: for the positive coefficient `3` the lower endpoint `0` is not optimal on
`[0, 5]`. -/
theorem wrong_endpoint : ¬ IsMaxOn (fun x : ℝ => 3 * x) (Icc 0 5) 0 := by
  rw [isMaxOn_Icc_iff (by norm_num)]
  rintro ⟨h, -⟩
  norm_num at h

/-- Infeasible boundary: with upper bound `-1` the program has no feasible point. -/
theorem infeasible : (boxLP 3 (-1)).feasible = ∅ :=
  feasible_boxLP_eq_empty 3 (by norm_num)

end MathlibExtTest.Geometry.LinearProgramming.OneVariableBox
