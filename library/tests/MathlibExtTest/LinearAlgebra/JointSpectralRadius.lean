/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.JointSpectralRadius

/-! # Small matrix families for the joint spectral radius -/

open Filter
open scoped Matrix.Norms.Operator NNReal Topology

namespace MathlibExtTest.JointSpectralRadius

local notation "M" => Matrix (Fin 1) (Fin 1) ℝ

private noncomputable def halfNorm : Seminorm ℝ M := (1 / 2 : ℝ≥0) • normSeminorm ℝ M

private theorem halfNorm_definite (x : M) (hx : halfNorm x = 0) : x = 0 := by
  simpa [halfNorm, smul_apply] using hx

private theorem halfNorm_one : halfNorm (1 : M) = (1 / 2 : ℝ) := by
  simp only [halfNorm, smul_apply, coe_normSeminorm, norm_one]
  change (↑(1 / 2 : ℝ≥0) : ℝ) * 1 = 1 / 2
  norm_num

private def zeroFamily : Bool → M := fun _ ↦ 0

-- The limit exists even when all positive-length products have norm zero.
example : Matrix.jointSpectralRadius zeroFamily = 0 := by
  apply tendsto_nhds_unique
    (Matrix.tendsto_jointSpectralRadius zeroFamily halfNorm halfNorm_definite)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hprod (w : Fin k → Bool) :
      (List.ofFn (fun j ↦ zeroFamily (w j))).reverse.prod = 0 := by
    cases k with
    | zero => exact (hk rfl).elim
    | succ n => simp [List.ofFn_succ, List.reverse_cons, List.prod_append, zeroFamily]
  simp_rw [hprod, map_zero, Finset.sup'_const,
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk))]

private def identityFamily : Bool → M := fun _ ↦ 1

-- Scaling the operator norm by one half gives a norm that is not submultiplicative.
example : ¬ (∀ x y : M, halfNorm (x * y) ≤ halfNorm x * halfNorm y) := by
  intro h
  have h1 := h 1 1
  rw [one_mul, halfNorm_one] at h1
  norm_num at h1

-- The same non-submultiplicative norm gives radius one for this family.
example : Matrix.jointSpectralRadius identityFamily = 1 := by
  apply tendsto_nhds_unique
    (Matrix.tendsto_jointSpectralRadius identityFamily halfNorm halfNorm_definite)
  have hprod {k : ℕ} (w : Fin k → Bool) :
      (List.ofFn (fun j ↦ identityFamily (w j))).reverse.prod = 1 := by
    simp [identityFamily, List.ofFn_const]
  simp_rw [hprod, Finset.sup'_const]
  rw [halfNorm_one]
  exact ((Real.continuous_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto' 0 1
    (Real.rpow_zero _)).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end MathlibExtTest.JointSpectralRadius
