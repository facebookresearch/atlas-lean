/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.SingularValueInterval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

open Module LinearMap Metric Set

noncomputable section

private abbrev E := EuclideanSpace ℂ (Fin 2)
private abbrev P : E →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : Fin 2 => ℂ) 0

-- A wide map: the one positive singular value is 1, but the domain-indexed list is [1,0].
-- Thus it is the entire interval, not the singleton {1}, that occurs on the unit sphere.
example : P.singularValues 1 = 0 ∧ (fun x => ‖P x‖) '' sphere 0 1 = Icc 0 1 := by
  have hn : finrank ℂ E = 2 := finrank_euclideanSpace_fin
  have hmin : P.singularValues 1 = 0 := by
    apply P.singularValues_eq_zero_iff_le_finrank_range.mpr
    simpa using Submodule.finrank_le P.range
  have H := image_norm_unitSphere_eq_Icc_singularValues P (by omega)
  rw [hn, show 2 - 1 = 1 from rfl, hmin] at H
  let u := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have hu : u ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr (OrthonormalBasis.norm_eq_one ..)
  have hPu : ‖P u‖ = 1 := by simp [P, u, EuclideanSpace.basisFun_apply]
  have h₁ : (1 : ℝ) ∈ Icc 0 (P.singularValues 0) := H ▸ ⟨u, hu, hPu⟩
  have htop : P.singularValues 0 ∈ (fun x => ‖P x‖) '' sphere 0 1 := by
    rw [H]; exact ⟨P.singularValues_nonneg 0, le_rfl⟩
  obtain ⟨x, hx, he⟩ := htop
  have hx' : ‖P x‖ ≤ 1 := (PiLp.norm_apply_le x 0).trans_eq (mem_sphere_zero_iff_norm.mp hx)
  exact ⟨hmin, H.trans (by rw [le_antisymm (he ▸ hx') h₁.2])⟩

-- The real line has a disconnected unit sphere. Multiplication by -3 has a singleton
-- interval of attainable norms; in particular, zero is not attained as it would be on the ball.
example : let T : ℝ →ₗ[ℝ] ℝ := (-3 : ℝ) • LinearMap.id
    T.singularValues 0 = 3 ∧ (fun x => ‖T x‖) '' sphere 0 1 = {3} := by
  intro T
  have hn : finrank ℝ ℝ = 1 := finrank_self ..
  have H := image_norm_unitSphere_eq_Icc_singularValues T (by omega)
  rw [hn, Nat.sub_self, Icc_self] at H
  have h₃ : (3 : ℝ) ∈ (fun x => ‖T x‖) '' sphere 0 1 := by
    refine ⟨1, mem_sphere_zero_iff_norm.mpr norm_one, ?_⟩
    norm_num [T, Real.norm_eq_abs]
  rw [H, mem_singleton_iff] at h₃
  exact ⟨h₃.symm, H.trans (by rw [h₃])⟩

-- The theorem does not require a positive-dimensional codomain.
example (T : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 0)) : (fun x => ‖T x‖) '' sphere 0 1 = {0} := by
  rw [image_norm_unitSphere_eq_Icc_singularValues T (by simp), finrank_self, Nat.sub_self, Icc_self]
  have hz : T = 0 := Subsingleton.elim _ _
  simp [hz]
