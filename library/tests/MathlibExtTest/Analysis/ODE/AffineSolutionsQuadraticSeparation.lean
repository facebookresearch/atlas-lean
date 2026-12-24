/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.AffineSolutionsQuadraticSeparation

/-! Tests for `MathlibExt.Analysis.ODE.affine_solutions_lost_in_separation`. -/

open Real MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.AffineSolutionsQuadraticSeparation

-- The member of the family with `D = -1` is defined everywhere and solves the equation.
example (x : ℝ) :
    HasDerivAt (fun x => x + 2 / (1 - (-1) * exp (2 * x)))
      ((x - (x + 2 / (1 - (-1) * exp (2 * x))) + 1) ^ 2) x :=
  affine_solutions_lost_in_separation.2.1 (-1) x (by nlinarith [exp_pos (2 * x)])

-- On an interval where `v` avoids `±1`, the member `D = -1` is recovered by the necessity part.
example : ∃ D : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 - D * exp (2 * x) ≠ 0 ∧
    x + 2 / (1 - (-1) * exp (2 * x)) = x + 2 / (1 - D * exp (2 * x)) := by
  refine affine_solutions_lost_in_separation.2.2.1 0 1 (fun x => x + 2 / (1 - (-1) * exp (2 * x)))
    (fun x _ => affine_solutions_lost_in_separation.2.1 (-1) x (by nlinarith [exp_pos (2 * x)]))
    (fun x _ => ⟨?_, ?_⟩)
  · have hq : 0 < 1 - (-1) * exp (2 * x) := by nlinarith [exp_pos (2 * x)]
    intro h
    have : 2 / (1 - (-1) * exp (2 * x)) = 0 := by linarith
    exact absurd this (div_ne_zero (by norm_num) hq.ne')
  · have hq : 0 < 1 - (-1) * exp (2 * x) := by nlinarith [exp_pos (2 * x)]
    intro h
    have h2 : 2 / (1 - (-1) * exp (2 * x)) = 2 := by linarith
    rw [div_eq_iff hq.ne'] at h2
    nlinarith [exp_pos (2 * x)]

-- The constant `0` does not solve `v' = 1 - v²`, while `1` and `-1` do.
example : ¬ ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (1 - 0 ^ 2) x := by
  rw [affine_solutions_lost_in_separation.2.2.2.1 0]
  norm_num

example : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (-1 : ℝ)) (1 - (-1) ^ 2) x :=
  (affine_solutions_lost_in_separation.2.2.2.1 (-1)).2 (Or.inr rfl)

-- `y = x + 2` is the family's member with `D = 0`, and `y = x` is no member at any point.
example : (fun x : ℝ => x + 2 / (1 - 0 * exp (2 * x))) = (fun x => x + 2) :=
  affine_solutions_lost_in_separation.2.2.2.2.2.2.2.1

example (D x : ℝ) (h : 1 - D * exp (2 * x) ≠ 0) : x + 2 / (1 - D * exp (2 * x)) ≠ x :=
  affine_solutions_lost_in_separation.2.2.2.2.2.2.2.2 D x h

end MathlibExtTest.Analysis.ODE.AffineSolutionsQuadraticSeparation
