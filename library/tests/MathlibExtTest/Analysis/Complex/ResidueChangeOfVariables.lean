/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.Complex.ResidueChangeOfVariables

@[expose] public section

open Filter Topology Complex

namespace MathlibExtTest.Analysis.Complex.ResidueChangeOfVariables

/-! ### Basic residues -/

-- The residue of `1 / z` at `0` is `1`.
example : residue (fun z : ℂ => z⁻¹) 0 = 1 := by
  simpa using residue_sub_inv (0 : ℂ)

private theorem eventually_differentiableAt_inv :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z :=
  eventually_nhdsWithin_of_forall fun _ hz => differentiableAt_inv hz

-- Linearity: the residue of `z⁻¹ + 3 z⁻¹` at `0` is `4`.
example : residue (fun z : ℂ => z⁻¹ + 3 * z⁻¹) 0 = 4 := by
  rw [residue_add eventually_differentiableAt_inv
      (eventually_differentiableAt_inv.mono fun z hz => hz.const_mul 3),
    residue_const_mul 3 eventually_differentiableAt_inv]
  have h : residue (fun z : ℂ => z⁻¹) 0 = 1 := by simpa using residue_sub_inv (0 : ℂ)
  rw [h]
  norm_num

-- Linearity with a holomorphic part: the residue of `3 / (z - 2) - z` at `2` is `3`.
example : residue (fun z : ℂ => 3 * (z - 2)⁻¹ - z) 2 = 3 := by
  have hinv : ∀ᶠ z in 𝓝[≠] (2 : ℂ), DifferentiableAt ℂ (fun z : ℂ => (z - 2)⁻¹) z :=
    eventually_nhdsWithin_of_forall fun z hz =>
      (differentiableAt_id.sub_const 2).inv (sub_ne_zero.mpr hz)
  rw [residue_sub (f := fun z : ℂ => 3 * (z - 2)⁻¹) (g := fun z : ℂ => z)
      (hinv.mono fun z hz => hz.const_mul 3) (Eventually.of_forall fun _ => differentiableAt_id),
    residue_const_mul 3 hinv, residue_sub_inv,
    residue_eq_zero_of_eventually_differentiableAt (f := fun z : ℂ => z)
      (Eventually.of_forall fun _ => differentiableAt_id)]
  norm_num

-- A function holomorphic at the point, here the exponential, has residue `0` there.
example : residue Complex.exp 0 = 0 :=
  residue_eq_zero_of_eventually_differentiableAt
    (Eventually.of_forall fun _ => differentiableAt_exp)

-- Translation: the residue of `1 / (z - 1)` at `1` is the residue of `1 / z` at `0`.
example : residue (fun z : ℂ => (z + -1)⁻¹) 1 = residue (fun z : ℂ => z⁻¹) 0 := by
  rw [residue_comp_add_const (fun z : ℂ => z⁻¹) 1 (-1)]
  norm_num

/-! ### Change of variables -/

-- The pullback of `dz / z` under `z = 2 w` is `dw / w`, with the same residue `1`.
example : residue (fun w : ℂ => (2 * w)⁻¹ * deriv (fun w : ℂ => 2 * w) w) 0 = 1 := by
  have h := residue_comp_mul_deriv (f := fun z : ℂ => z⁻¹) (φ := fun w : ℂ => 2 * w) (w₀ := 0)
    (by simpa using eventually_differentiableAt_inv)
    (Eventually.of_forall fun w => (differentiableAt_id.const_mul 2))
    (by simp)
  simp only [mul_zero] at h
  rw [h]
  simpa using residue_sub_inv (0 : ℂ)

-- A coordinate change with derivative `3` at the centre: under `z = exp (3 w) - 1`, the residue
-- of `1 / z + 5` at `0` (which is `1`) is unchanged.
private theorem hasDerivAt_exp_three_mul_sub_one (w : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.exp (3 * w) - 1) (Complex.exp (3 * w) * 3) w := by
  have h := ((hasDerivAt_id w).const_mul (3 : ℂ)).cexp
  simpa using h.sub_const 1

example :
    residue (fun w : ℂ => ((Complex.exp (3 * w) - 1)⁻¹ + 5) *
      deriv (fun w : ℂ => Complex.exp (3 * w) - 1) w) 0 = 1 := by
  have hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z : ℂ => z⁻¹ + 5) z :=
    eventually_differentiableAt_inv.mono fun z hz => hz.add_const 5
  have h := residue_comp_mul_deriv (f := fun z : ℂ => z⁻¹ + 5)
    (φ := fun w : ℂ => Complex.exp (3 * w) - 1) (w₀ := 0) (by simpa using hf)
    (Eventually.of_forall fun w => (hasDerivAt_exp_three_mul_sub_one w).differentiableAt)
    (by rw [(hasDerivAt_exp_three_mul_sub_one 0).deriv]; simp)
  simp only [mul_zero, Complex.exp_zero, sub_self] at h
  rw [h, residue_add eventually_differentiableAt_inv
    (Eventually.of_forall fun _ => differentiableAt_const _),
    residue_eq_zero_of_eventually_differentiableAt (f := fun _ : ℂ => (5 : ℂ))
      (Eventually.of_forall fun _ => differentiableAt_const _), add_zero]
  simpa using residue_sub_inv (0 : ℂ)

-- An essential singularity: the residue of `exp (1 / z)` at `0` is unchanged by the coordinate
-- change `z = exp w - 1`.
example :
    residue (fun w : ℂ => Complex.exp (Complex.exp w - 1)⁻¹ * deriv (fun w => Complex.exp w - 1) w)
      0 = residue (fun z : ℂ => Complex.exp z⁻¹) 0 := by
  have h := residue_comp_mul_deriv_of_analyticAt (f := fun z : ℂ => Complex.exp z⁻¹)
    (φ := fun w : ℂ => Complex.exp w - 1) (w₀ := 0) (by
      simp only [Complex.exp_zero, sub_self]
      exact eventually_nhdsWithin_of_forall fun z hz =>
        differentiableAt_exp.comp z (differentiableAt_inv hz))
    (by fun_prop) (by simp [Complex.exp_zero])
  simpa only [Complex.exp_zero, sub_self] using h

end MathlibExtTest.Analysis.Complex.ResidueChangeOfVariables
