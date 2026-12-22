/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The constant-metric smoothness check adapts `Mathlib/Geometry/Manifold/Riemannian/Basic.lean`.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved. Author: Sébastien Gouëzel.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

import Domains.Biology.Dynamics.ReactionDiffusionGrowingManifold

open Bundle Set WantedExt.Biology.ReactionDiffusionGrowingManifoldWanted
open scoped Manifold ContDiff

namespace DomainsTest.Biology.ReactionDiffusionGrowingManifold

noncomputable section

private abbrev HalfPlane := EuclideanHalfSpace 2

private def planeInclusion : Material →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, 0]

private def planeRestriction : Ambient →L[ℝ] Material :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1]

private theorem plane_pairing (a b : Material) :
    inner ℝ (planeInclusion a) (planeInclusion b) = inner ℝ a b := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply]
  simp only [Finset.univ_eq_empty, Finset.sum_empty]
  change a 0 * b 0 + (a 1 * b 1 + (0 * 0 + 0)) = a 0 * b 0 + (a 1 * b 1 + 0)
  ring

set_option backward.isDefEq.respectTransparency false in
private def flatMetric : SurfaceMetric HalfPlane where
  inner _ := innerSL ℝ (E := Material)
  symm _ v w := real_inner_comm (F := Material) w v
  pos _ v hv := by
    exact (real_inner_self_pos (x := (show Material from v))).mpr hv
  isVonNBounded _ := (riemannianMetricVectorSpace Material).isVonNBounded (0 : Material)
  contMDiff := by
    intro p
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := innerSL ℝ (E := Material))
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
    rename_i q
    exact congrArg (fun L : Material →L[ℝ] Material => inner ℝ (L v) (L w))
      (fderivWithin_extChartAt_comp_extChartAt_symm_range (I := 𝓡∂ 2) (x := q))

/-- A stationary embedded half-plane with its induced Euclidean metric. -/
private def stationaryPlane : GrowingSurface HalfPlane where
  metric _ := flatMetric
  embedding _ := planeInclusion ∘ (𝓡∂ 2)
  smooth := ((planeInclusion.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff).comp
    contMDiff_snd).contMDiffOn
  embedded _ _ := by
    have leftInv : Function.LeftInverse planeRestriction planeInclusion := by
      intro z
      ext i
      fin_cases i <;> rfl
    have he := Topology.IsEmbedding.of_leftInverse leftInv planeRestriction.continuous
      planeInclusion.continuous
    exact he.comp (𝓡∂ 2).isClosedEmbedding.isEmbedding
  induced _ _ p w z := by
    have hp := ((𝓡∂ 2).contMDiff (n := 1)).mdifferentiable one_ne_zero p
    have hd := mfderiv_comp p (planeInclusion.differentiable.mdifferentiable ((𝓡∂ 2) p)) hp
    have hi : mfderiv (𝓡∂ 2) 𝓘(ℝ, Material) (𝓡∂ 2) p = ContinuousLinearMap.id ℝ _ :=
      mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := p)
    rw [hi, mfderiv_eq_fderiv, planeInclusion.fderiv] at hd
    rw [hd]
    exact (plane_pairing w z).symm

example (p : HalfPlane) : velocity stationaryPlane 0 p = 0 := by
  simp [velocity, stationaryPlane]

-- The collapsed polar centre is not a regular coordinate point, even with positive axes.
example : areaDensity (ellipse (fun _ => 2) (fun _ => 3)) 0 0 = 0 := by
  have hcol : fderiv ℝ (ellipse (fun _ => 2) (fun _ => 3) 0) 0
      (EuclideanSpace.single 1 1) = 0 := by
    let c := fun r : ℝ => r • (EuclideanSpace.single 1 1 : Material)
    have hconst : ellipse (fun _ => 2) (fun _ => 3) 0 ∘ c = fun _ => 0 := by
      funext r
      ext i
      fin_cases i <;> simp [ellipse, c]
    by_cases hd : DifferentiableAt ℝ (ellipse (fun _ => 2) (fun _ => 3) 0) (0 : Material)
    · have hc : HasDerivAt c (EuclideanSpace.single 1 1) 0 := by
        simpa [c] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 1 : Material)
      have d := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [c])).deriv
      rw [hconst, deriv_const] at d
      exact d.symm
    · simp [fderiv_zero_of_not_differentiableAt hd]
  simp [areaDensity, metricTensor, Matrix.det_fin_two, hcol]

-- In the sheared chart (u,v) ↦ (u+v,v,0), the mixed inverse-metric term cancels the
-- diagonal contribution to the second flux component for concentration u+v.
private def shear : Material →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi
      ![EuclideanSpace.proj 0 + EuclideanSpace.proj 1, EuclideanSpace.proj 1, 0]

example (x : Material) : coordinateFlux (fun _ => shear) (fun y => y 0 + y 1) 0 x
    (EuclideanSpace.single 1 1) = 0 := by
  have hg : metricTensor (fun _ => shear) 0 x = !![1, 1; 1, 2] := by
    ext i j
    simp only [metricTensor, shear.fderiv, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply]
    fin_cases i <;> fin_cases j <;> norm_num [shear, PiLp.proj_apply, EuclideanSpace.proj]
  have hi : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2, -1; -1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  let L : Material →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  change coordinateFlux (fun _ => shear) L 0 x _ = 0
  simp only [coordinateFlux, hg, hi, Fin.sum_univ_two, spatialDerivative, L.fderiv]
  norm_num [L, EuclideanSpace.proj]

end

end DomainsTest.Biology.ReactionDiffusionGrowingManifold
