/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.ZMod.Basic
import MathlibExt.RingTheory.Polynomial.RegularDifferences

open Polynomial

-- The leading coefficient of 2X is a zero divisor, but the differences on {0, 1} are not.
example : (1 : ZMod 4) - 0 ∈ nonZeroDivisors (ZMod 4) ∧
    (({0, 1} : Finset (ZMod 4)).filter (fun x => (C (2 : ZMod 4) * X).eval x = 0)).card ≤ 1 := by
  have hd := natDegree_C_mul_X (2 : ZMod 4) (by decide)
  have hp : C (2 : ZMod 4) * X ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ Nat.zero_lt_one)
  obtain ⟨hreg, hcard⟩ := RegularDifferences.bound {0, 1} (by simp) (by decide) _ hp
  exact ⟨hreg 1 (by decide) 0 (by decide) (by decide), hcard.trans_eq hd⟩

-- On {0, 2} the difference 2 kills 2, and both points are roots of the same linear polynomial.
example : (2 : ZMod 4) * 2 = 0 ∧
    (C (2 : ZMod 4) * X).natDegree <
      (({0, 2} : Finset (ZMod 4)).filter (fun x => (C (2 : ZMod 4) * X).eval x = 0)).card := by
  rw [natDegree_C_mul_X _ (by decide)]
  simp only [eval_mul, eval_C, eval_X]
  decide
