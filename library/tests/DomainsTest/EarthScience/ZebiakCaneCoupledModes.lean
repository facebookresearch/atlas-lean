/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.EarthScience.ZebiakCaneCoupledModes
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Tests for unstable coupled modes of a Zebiak–Cane linearization

With the identity as coupled tendencies, every nonzero mode is unstable with growth rate `1`;
with zero tendencies, no mode is unstable.
-/

namespace Domains.EarthScience.ZebiakCaneTest

open MetaMathlibExt Domains.EarthScience.ZebiakCane

/-- The Jacobian matrix of the identity tendencies is the identity matrix. -/
theorem jacobianMatrix_id (Xbar : Fin (899 + 540) → ℝ) :
    jacobianMatrix (fun X => X) Xbar = 1 := by
  change jacobianMatrix id Xbar = 1
  rw [jacobianMatrix_eq_toMatrix'_fderiv _ _ differentiableAt_id, fderiv_id]
  exact LinearMap.toMatrix'_id

/-- With the identity as coupled tendencies, every nonzero mode is unstable with
eigenvalue `1`. -/
example (Xbar : Fin (899 + 540) → ℝ) (v : (Fin 899 → ℂ) × (Fin 540 → ℂ))
    (hv : Fin.append v.1 v.2 ≠ 0) : IsUnstableCoupledMode (fun X => X) Xbar 1 v := by
  unfold IsUnstableCoupledMode
  refine ⟨⟨?_, hv⟩, by simp⟩
  rw [Module.End.mem_eigenspace_iff, jacobianMatrix_id]
  simp

/-- With zero coupled tendencies, no mode is unstable: the only eigenvalue is `0`. -/
example (Xbar : Fin (899 + 540) → ℝ) (lam : ℂ) (v : (Fin 899 → ℂ) × (Fin 540 → ℂ)) :
    ¬ IsUnstableCoupledMode (fun _ => 0) Xbar lam v := by
  unfold IsUnstableCoupledMode
  rintro ⟨⟨hmem, hne⟩, hre⟩
  rw [Module.End.mem_eigenspace_iff] at hmem
  have hJ : jacobianMatrix (fun _ : Fin (899 + 540) → ℝ => (0 : Fin (899 + 540) → ℝ)) Xbar = 0 := by
    ext i j
    simp [jacobianMatrix]
  rw [hJ] at hmem
  simp only [Matrix.map_zero _ Complex.ofReal_zero, Matrix.mulVecLin_zero, LinearMap.zero_apply]
    at hmem
  rcases smul_eq_zero.mp hmem.symm with h | h
  · simp [h] at hre
  · exact hne h

end Domains.EarthScience.ZebiakCaneTest
