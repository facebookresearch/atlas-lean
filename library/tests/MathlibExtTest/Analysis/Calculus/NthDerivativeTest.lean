/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.NthDerivativeTest
import Mathlib.Tactic

namespace MetaMathlibExt

open Set

/-- `x ↦ x ^ 4` has vanishing first three derivatives and fourth derivative `24 > 0` at `0`,
so the even case gives a strict local minimum there; the second-derivative test does not apply,
since the second derivative vanishes at `0`. -/
example : IsStrictLocalMin (fun x : ℝ => x ^ 4) 0 := by
  refine isStrictLocalMin_of_iteratedDeriv_pos (a := -1) (b := 1) (n := 4) (by norm_num)
    (fun m hm => ((contDiff_id.pow 4).differentiable_iteratedDeriv m (n := 4)
      (by exact_mod_cast hm)).differentiableOn) (by norm_num) (by decide) ?_ ?_
  · intro k hk hk4
    simp
    omega
  · simp

/-- `x ↦ -x ^ 4` has a strict local maximum at `0` by the even case. -/
example : IsStrictLocalMax (fun x : ℝ => -x ^ 4) 0 := by
  refine isStrictLocalMax_of_iteratedDeriv_neg (a := -1) (b := 1) (n := 4) (by norm_num)
    (fun m hm => ((contDiff_id.pow 4).neg.differentiable_iteratedDeriv m (n := 4)
      (by exact_mod_cast hm)).differentiableOn) (by norm_num) (by decide) ?_ ?_
  · intro k hk hk4
    simp
    omega
  · simp

/-- `x ↦ x ^ 3` has vanishing first two derivatives and third derivative `6 ≠ 0` at `0`, so
the odd case says `0` is neither a local minimum nor a local maximum. -/
example : ¬ IsLocalMin (fun x : ℝ => x ^ 3) 0 ∧ ¬ IsLocalMax (fun x : ℝ => x ^ 3) 0 := by
  refine not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_ne_zero (a := -1) (b := 1) (n := 3)
    (by norm_num) (fun m hm => ((contDiff_id.pow 3).differentiable_iteratedDeriv m (n := 3)
      (by exact_mod_cast hm)).differentiableOn) (by decide) ?_ ?_
  · intro k hk hk3
    simp
    omega
  · simp

/-- The case `n = 1` of the odd test: a nonzero first derivative rules out a local extremum. -/
example : ¬ IsLocalMin (fun x : ℝ => x) 0 ∧ ¬ IsLocalMax (fun x : ℝ => x) 0 := by
  refine not_isLocalMin_and_not_isLocalMax_of_iteratedDeriv_ne_zero (a := -1) (b := 1) (n := 1)
    (by norm_num) (fun m hm => (contDiff_id.differentiable_iteratedDeriv m (n := 1)
      (by exact_mod_cast hm)).differentiableOn) (by decide) (fun k hk hk1 => by omega) ?_
  simp

end MetaMathlibExt
