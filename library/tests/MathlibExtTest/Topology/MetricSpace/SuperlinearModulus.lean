/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.SuperlinearModulus

open Real Set Filter Topology
open scoped NNReal

-- A local quadratic increment from zero forces a right derivative of zero, although the
-- function is not constant on the half-line: the estimate is at just one point.
example : HasDerivWithinAt (fun x : ℝ => x ^ 2) 0 (Ici 0) 0 := by
  apply hasDerivWithinAt_zero_of_superlinear_increments (K := 1) (r := 2) (by norm_num)
  filter_upwards with y
  simp [Real.norm_eq_abs]

-- The interval result compares the two endpoints, not just interior points.
example {f : ℝ → ℝ} (hf : HolderOnWith 7 2 f (Icc (-1) 1)) : f (-1) = f 1 :=
  hf.subsingleton_image_of_one_lt (s := Icc (-1) 1) inferInstance (by norm_num)
    (mem_image_of_mem f (by norm_num)) (mem_image_of_mem f (by norm_num))

-- At exponent one the identity is Lipschitz, but no constant can give it exponent two here.
example (K : ℝ≥0) : ¬ HolderOnWith K 2 (id : ℝ → ℝ) (Icc 0 1) := by
  intro h
  have hsub := h.subsingleton_image_of_one_lt (s := Icc 0 1) inferInstance (by norm_num)
  exact zero_ne_one (hsub (mem_image_of_mem id (by simp : (0 : ℝ) ∈ Icc 0 1))
    (mem_image_of_mem id (by simp : (1 : ℝ) ∈ Icc 0 1)))

-- The global exercise also eliminates every nonzero slope of an affine function.
example (m b : ℝ) (h : ∀ x y : ℝ, |(m * x + b) - (m * y + b)| ≤ |x - y| ^ 2) : m = 0 := by
  obtain ⟨c, hc⟩ := exists_eq_const_of_quadratic_increment_bound (f := fun x => m * x + b) h
  have hz := hc 0
  have ho := hc 1
  linarith
