/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ErdosProblem1130
import Mathlib.Tactic.Ring

/-!
# Tests for the minimum interval peak of the Lebesgue function

With two nodes supplied in reverse order, the two linear basis functions are nonnegative
throughout the hull and sum to one. The extended sorted nodes include both end gaps, even
when those gaps collapse to singletons.
-/

open MathlibExt.Combinatorics.ErdosProblem1130Wanted Finset Polynomial

example {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    Lagrange.lebesgueFunction ![b, a] t = 1 := by
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Lagrange.lebesgueFunction, Fin.sum_univ_two]
  simp only [Lagrange.evalBasis, hu,
    Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor,
    eval_mul, eval_C, eval_sub, eval_X]
  change |(b - a)⁻¹ * (t - a)| + |(a - b)⁻¹ * (t - b)| = 1
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le)) (sub_nonneg.mpr ht.1)),
    abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hab.le))
      (sub_nonpos.mpr ht.2)), ← neg_sub b a, inv_neg]
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, show t - a - (t - b) = b - a by ring,
    inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne')]

example : extendedNode ![(-1 : ℝ), 1] 0 = extendedNode ![(-1 : ℝ), 1] 1 ∧
    extendedNode ![(-1 : ℝ), 1] 2 = extendedNode ![(-1 : ℝ), 1] 3 := by
  constructor <;> rfl
