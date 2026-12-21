/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LemniscateComponentZero

/-!
# Tests for zeros in the components of an open polynomial lemniscate

For `P = X ^ 2 - 1` and `c = 1`, the point `1 / 2` lies in the set `|P| < 1`, so its component
contains a zero of `P`. The hypothesis that `P` is nonconstant is needed: for the constant
polynomial `1` and `c = 2` the set is all of `ℂ`, and no point of it is a zero.
-/

open Polynomial
open MathlibExt.Analysis.ErdosProblem1047Wanted (componentsIn)

namespace LemniscateComponentZeroTests

/-- The component of `{z | |z ^ 2 - 1| < 1}` through `1 / 2` contains a zero of `X ^ 2 - 1`. -/
example : ∃ z ∈ connectedComponentIn {z : ℂ | ‖(X ^ 2 - C 1 : ℂ[X]).eval z‖ < 1} (1 / 2),
    (X ^ 2 - C 1 : ℂ[X]).eval z = 0 := by
  have hdeg : 0 < (X ^ 2 - C 1 : ℂ[X]).natDegree := by
    rw [natDegree_X_pow_sub_C]
    norm_num
  have hmem : (1 / 2 : ℂ) ∈ {z : ℂ | ‖(X ^ 2 - C 1 : ℂ[X]).eval z‖ < 1} := by
    change ‖(X ^ 2 - C 1 : ℂ[X]).eval (1 / 2)‖ < 1
    rw [eval_sub, eval_pow, eval_X, eval_C,
      show (1 / 2 : ℂ) ^ 2 - 1 = ((-3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  exact exists_eval_eq_zero_of_mem_componentsIn hdeg ⟨1 / 2, hmem, rfl⟩

/-- The constant polynomial `1` has no zero in the component of `{z | |1| < 2} = ℂ` through `0`. -/
example : ¬ ∃ z ∈ connectedComponentIn {z : ℂ | ‖(C 1 : ℂ[X]).eval z‖ < 2} 0,
    (C 1 : ℂ[X]).eval z = 0 := by
  rintro ⟨z, -, hz⟩
  simp at hz

end LemniscateComponentZeroTests
