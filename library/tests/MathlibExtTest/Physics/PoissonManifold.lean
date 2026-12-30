/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Physics.PoissonManifold

/-!
# Tests for Poisson manifolds and Hamiltonian vector fields
-/

namespace MathlibExtTest.Physics.PoissonManifold

open scoped Manifold ContDiff
open MathlibExt.Physics.PoissonManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]

-- The Hamiltonian vector field of a function vanishes on that function, by skew-symmetry.
example (B : PoissonBracket I P) (h : C^∞⟮I, P; ℝ⟯) : B.hamiltonianVectorField h h = 0 := by
  rw [PoissonBracket.hamiltonianVectorField_apply]
  ext x
  have hx := DFunLike.congr_fun (B.skew h h) x
  rw [ContMDiffMap.coe_neg, Pi.neg_apply] at hx
  rw [ContMDiffMap.coe_zero, Pi.zero_apply]
  linarith

-- The constant function one is a Casimir function, by the Leibniz rule.
example (B : PoissonBracket I P) : B.IsCasimir 1 := by
  rw [PoissonBracket.isCasimir_iff_forall]
  intro f
  have h := B.leibniz 1 1 f
  rw [one_mul, one_mul, mul_one] at h
  exact add_eq_left.1 h.symm

-- A Casimir function has vanishing Hamiltonian vector field.
example (B : PoissonBracket I P) : B.hamiltonianVectorField 1 = 0 := by
  rw [← PoissonBracket.isCasimir_iff_hamiltonianVectorField_eq_zero,
    PoissonBracket.isCasimir_iff_forall]
  intro f
  have h := B.leibniz 1 1 f
  rw [one_mul, one_mul, mul_one] at h
  exact add_eq_left.1 h.symm

-- The canonical bracket of the position and the momentum of one degree of freedom is one.
example (x : PhaseSpace 1) :
    (canonicalBracket 1).bracket (positionCoord 0) (momentumCoord 0) x = 1 := by
  rw [← PoissonBracket.hamiltonianVectorField_apply, hamiltonianVectorField_positionCoord,
    coe_momentumCoord]
  have hd : HasFDerivAt (fun y : PhaseSpace 1 => y.2 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) x :=
    ((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
  rw [hd.fderiv]
  simp

-- The canonical bracket of the momentum and the position of one degree of freedom is minus one.
example (x : PhaseSpace 1) :
    (canonicalBracket 1).bracket (momentumCoord 0) (positionCoord 0) x = -1 := by
  rw [← PoissonBracket.hamiltonianVectorField_apply, hamiltonianVectorField_momentumCoord,
    coe_positionCoord]
  have hd : HasFDerivAt (fun y : PhaseSpace 1 => y.1 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))) x :=
    ((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
  rw [hd.fderiv]
  simp

end MathlibExtTest.Physics.PoissonManifold
