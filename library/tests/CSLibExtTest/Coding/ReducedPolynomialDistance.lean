/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReducedPolynomialDistance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! # Sharp high-order examples over the ternary field -/

namespace Cslib.CodingTheory.ReedMullerTests.Reduced

open ReedMuller MvPolynomial Finset

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3

-- In two variables r=3=q is outside the low-order distance theorem. Only (0,1) and (0,2)
-- survive for (1−X₀²)X₁. The support therefore attains the asserted bound at s=t=1.
private noncomputable def p : MvPolynomial (Fin 2) F := (1 - X 0 ^ 2) * X 1

example : #{x | eval x p ≠ 0} = 2 := by
  have test (x : Fin 2 → F) : eval x p ≠ 0 ↔ x 0 = 0 ∧ x 1 ≠ 0 := by
    simp only [p, map_mul, map_sub, map_one, map_pow, eval_X]
    revert x
    decide
  simp_rw [test]
  decide

example (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) (hr : ∀ i, f.degreeOf i < 3)
    (hd : f.totalDegree ≤ 3) : 2 ≤ #{x | eval x f ≠ 0} := by
  simpa [F, ZMod.card] using card_nonzero_eval_ge (s := 1) (t := 1) f hf
    (by simpa [F, ZMod.card] using hr) (by norm_num [F, ZMod.card]) (by norm_num [F, ZMod.card])
    (by simpa [F, ZMod.card] using hd)

-- A zero residual budget t=0 at r=4 in three variables still gives a nonzero word of size 3.
example : ∃ f : MvPolynomial (Fin 3) F, f ≠ 0 ∧ (∀ i, f.degreeOf i < 3) ∧
    f.totalDegree ≤ 4 ∧ #{x | eval x f ≠ 0} = 3 := by
  simpa [F, ZMod.card] using exists_reduced_eval_at_bound (F := F) (m := 3) (s := 2) (t := 0)
    (by norm_num [F, ZMod.card]) (by norm_num [F, ZMod.card])

-- The smooth estimate has a real exponent: at m=2, q=3, r=3 it gives √3 ≤ 2.
example : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
  norm_num at *
  convert rpow_le_grid_bound (q := 3) (m := 2) (s := 1) (t := 1) (by decide) (by decide)
    (by decide) using 1
  norm_num

end Cslib.CodingTheory.ReedMullerTests.Reduced
