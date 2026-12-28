/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.RationalPolynomialPredicate
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.Planning.MotionPlanning

open Cslib.Planning.MotionPlanning
open RationalPolynomialPredicate (atom)
open MvPolynomial (C X aeval)

private noncomputable def shifted : MvPolynomial (Fin 1) ℚ := X 0 - C (1 / 2)

-- Equality, disequality and all four inequalities at the boundary.
example : (atom shifted .eq).eval (fun _ => 1 / 2) := by
  change aeval (fun _ => (1 / 2 : ℝ)) shifted = 0
  norm_num [shifted]

example : ¬ (atom shifted .ne).eval (fun _ => 1 / 2) := by
  change ¬ aeval (fun _ => (1 / 2 : ℝ)) shifted ≠ 0
  norm_num [shifted]

example : ((atom shifted .le).and (atom shifted .ge)).eval (fun _ => 1 / 2) := by
  let t : ℝ := aeval (fun _ => (1 / 2 : ℝ)) shifted
  change t ≤ 0 ∧ 0 ≤ t
  norm_num [t, shifted]

example : ¬ ((atom shifted .lt).or (atom shifted .gt)).eval (fun _ => 1 / 2) := by
  let t : ℝ := aeval (fun _ => (1 / 2 : ℝ)) shifted
  change ¬ (t < 0 ∨ 0 < t)
  norm_num [t, shifted]

-- The same nested formula holds to the left and does not hold to the right.
private noncomputable def nonpositive : RationalPolynomialPredicate 1 :=
  ((atom shifted .lt).or (atom shifted .eq)).and (atom shifted .gt).not

example : nonpositive.eval (fun _ => 0) := by
  let t : ℝ := aeval (fun _ => (0 : ℝ)) shifted
  change (t < 0 ∨ t = 0) ∧ ¬ 0 < t
  norm_num [t, shifted]

example : ¬ nonpositive.eval (fun _ => 1) := by
  let t : ℝ := aeval (fun _ => (1 : ℝ)) shifted
  change ¬ ((t < 0 ∨ t = 0) ∧ ¬ 0 < t)
  norm_num [t, shifted]

-- With no coordinates, the polynomial can still be a rational constant.
example : (atom (C (-1 / 2) : MvPolynomial (Fin 0) ℚ) .lt).eval Fin.elim0 := by
  change aeval Fin.elim0 (C (-1 / 2 : ℚ) : MvPolynomial (Fin 0) ℚ) < (0 : ℝ)
  norm_num

end CSLibExtTest.Planning.MotionPlanning
