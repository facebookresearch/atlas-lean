/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ParametricPrimitive

open ParametricPrimitive Function

-- Reversing the integration interval matters even for a constant integrand.
example : primitive (fun _ => 3) (fun _ _ => 2) 7 (-2) = -1 := by norm_num [primitive]

private def kink (x t : ℝ) := x + |t|
private lemma kink_cont : Continuous kink.uncurry := continuous_fst.add continuous_snd.abs
private lemma kink_dx (x t : ℝ) : HasDerivAt (fun z => kink z t) 1 x :=
  (hasDerivAt_id x).add_const _

-- At (2,0) there is no derivative of the integrand with respect to t, but the primitive
-- has both derivatives. Its joint differential evaluates on a concrete tangent vector.
example : (fderiv ℝ (primitive id kink).uncurry (2,0)) (3,4) = 11 := by
  have H := hasFDerivAt_primitive (g := id) contDiff_id kink_cont (d := fun _ _ => 1)
    continuous_const kink_dx 2 0
  rw [H.fderiv]; norm_num [kink, ContinuousLinearMap.coprod_apply]

example : ContDiff ℝ 1 (primitive id kink).uncurry ∧ primitive id kink 2 0 = 2 ∧
    deriv (primitive id kink 2) 0 = 2 := by
  obtain ⟨h, h₀, h'⟩ := contDiff_primitive_and_initial_value (g := id) contDiff_id kink_cont
    (d := fun _ _ => 1) continuous_const kink_dx
  exact ⟨h, h₀ 2, by simpa [kink] using (h' 2 0).deriv⟩

-- A nonconstant initial value is recovered by the uniqueness result even for negative y.
example : primitive (fun x => x ^ 2) (fun x _ => x) 2 (-3) = -2 := by
  have h := eq_primitive_of_initial_value (h := fun x _ => x) continuous_fst
    (G := fun x y => x ^ 2 + x*y) (g := fun x => x ^ 2) (by simp) (fun x y => by
      simpa using ((hasDerivAt_id y).const_mul x).const_add (x^2))
  rw [← h]; norm_num
