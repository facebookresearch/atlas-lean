/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.GlobalRealInversion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open RealAnalysis Function

-- No explicit inverse is needed for the strictly increasing cubic.
example : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LeftInverse g (fun x => x + x ^ 3) ∧
    RightInverse g (fun x => x + x ^ 3) := by
  apply exists_contDiff_inverse_of_deriv_lower_bound (k := 1) (by fun_prop) zero_lt_one
  intro x
  have hx : HasDerivAt (fun y : ℝ => y + y ^ 3) (1 + 3 * x ^ 2) x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub] using
      (hasDerivAt_id x).fun_add (hasDerivAt_pow 3 x)
  rw [hx.deriv]
  nlinarith [sq_nonneg x]

-- A uniform lower bound of two certifies bijectivity of this affine map.
example : Bijective (fun x : ℝ => 2 * x + 1) := by
  apply bijective_of_deriv_lower_bound (k := 2) (by fun_prop) (by norm_num)
  intro x
  have hd : HasDerivAt (fun y : ℝ => 2 * y + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  exact hd.deriv.ge

-- Without a strictly positive uniform lower bound the range can miss an actual real value.
example : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, 0 < deriv f x) ∧
    ∃ y, ∀ x, f x ≠ y := by
  obtain ⟨f, hf, hpos, hns⟩ := exists_contDiff_deriv_pos_not_surjective
  obtain ⟨y, hy⟩ := not_forall.mp hns
  exact ⟨f, hf.differentiable one_ne_zero, hpos, y, fun x hx => hy ⟨x, hx⟩⟩
