/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosineProductIntegral

/-!
# Tests for integrals of products of cosines with integer frequencies

The tests evaluate the period integral of `cos (k θ)` at zero and nonzero frequencies, check the
product formula on a repeated entry (the two positions of equal entries count separately), and
evaluate the integral of `cos θ cos θ`, `cos θ cos 2θ` and `cos θ cos 2θ cos 3θ` by counting sets
of positions.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.Trigonometric.CosineProductIntegral

open Real MetaMathlibExt

/-- The constant `cos (0 θ) = 1` integrates to the length of the period: for the one-entry list
`[0]`, both sets of positions balance. -/
example : ∫ θ in (0 : ℝ)..2 * π, cos (((0 : ℤ) : ℝ) * θ) = 2 * π := by
  have h := integral_prod_map_cos_intCast_mul [0]
  rw [show ([0] : List ℤ).sublists.countP (fun s => 2 * s.sum = ([0] : List ℤ).sum) = 2 by
    decide] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h]
  norm_num

/-- A nonzero frequency, negative included, integrates to `0` over a full period: for the
one-entry list `[-3]`, no set of positions balances. -/
example : ∫ θ in (0 : ℝ)..2 * π, cos (((-3 : ℤ) : ℝ) * θ) = 0 := by
  have h := integral_prod_map_cos_intCast_mul [-3]
  rw [show ([-3] : List ℤ).sublists.countP (fun s => 2 * s.sum = ([-3] : List ℤ).sum) = 0 by
    decide] at h
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h]
  simp

/-- With a repeated entry, both positions count: `cos x · cos x = (1 + cos (2x)) / 2`. -/
example (x : ℝ) : ([x, x].map cos).prod = (1 + cos (2 * x)) / 2 := by
  have hs : ([x, x] : List ℝ).sublists = [[], [x], [x], [x, x]] := rfl
  rw [prod_map_cos_eq_sum_sublists, hs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil]
  rw [show 2 * 0 - (x + (x + 0)) = -(2 * x) by ring, show 2 * (x + 0) - (x + (x + 0)) = 0 by ring,
    show 2 * (x + (x + 0)) - (x + (x + 0)) = 2 * x by ring, cos_neg, cos_zero]
  ring

/-- `cos² θ` integrates to `π` over a full period: two of the four sets of positions balance. -/
example : ∫ θ in (0 : ℝ)..2 * π, ([1, 1].map fun a : ℤ => cos ((a : ℝ) * θ)).prod = π := by
  rw [integral_prod_map_cos_intCast_mul,
    show ([1, 1] : List ℤ).sublists.countP (fun s => 2 * s.sum = ([1, 1] : List ℤ).sum) = 2 by
      decide]
  norm_num
  ring

/-- `cos θ cos 2θ` integrates to `0`: no set of positions balances `1` and `2`. -/
example : ∫ θ in (0 : ℝ)..2 * π, ([1, 2].map fun a : ℤ => cos ((a : ℝ) * θ)).prod = 0 := by
  rw [integral_prod_map_cos_intCast_mul,
    show ([1, 2] : List ℤ).sublists.countP (fun s => 2 * s.sum = ([1, 2] : List ℤ).sum) = 0 by
      decide]
  simp

/-- `cos θ cos 2θ cos 3θ` integrates to `π / 2`: the sets `{3}` and `{1, 2}` balance. -/
example :
    ∫ θ in (0 : ℝ)..2 * π, ([1, 2, 3].map fun a : ℤ => cos ((a : ℝ) * θ)).prod = π / 2 := by
  rw [integral_prod_map_cos_intCast_mul,
    show ([1, 2, 3] : List ℤ).sublists.countP
      (fun s => 2 * s.sum = ([1, 2, 3] : List ℤ).sum) = 2 by decide]
  norm_num
  ring

/-- The criterion on a negative entry: `cos θ cos (-θ)` has nonzero integral. -/
example : (∫ θ in (0 : ℝ)..2 * π, ([1, -1].map fun a : ℤ => cos ((a : ℝ) * θ)).prod) ≠ 0 :=
  (integral_prod_map_cos_intCast_mul_ne_zero_iff _).2 ⟨[], List.nil_sublist _, by decide⟩

/-- The criterion on an odd total: `cos θ cos 2θ cos 4θ` integrates to `0`. -/
example : (∫ θ in (0 : ℝ)..2 * π, ([1, 2, 4].map fun a : ℤ => cos ((a : ℝ) * θ)).prod) = 0 := by
  by_contra h
  obtain ⟨s, -, hs⟩ := (integral_prod_map_cos_intCast_mul_ne_zero_iff _).1 h
  simp only [List.sum_cons, List.sum_nil] at hs
  omega

end MathlibExtTest.Analysis.SpecialFunctions.Trigonometric.CosineProductIntegral
