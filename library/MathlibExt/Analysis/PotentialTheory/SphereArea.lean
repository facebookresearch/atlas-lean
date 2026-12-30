/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import MathlibExt.Analysis.InnerProductSpace.DirichletSpectrum

/-!
# Area of a Euclidean sphere

The map $u\mapsto su$ takes the unit sphere onto the sphere of radius $s>0$. Their tangent
planes at $u$ and $su$ are both $u^\perp$. In this parametrization the area element is the
unit sphere's polar measure multiplied by the absolute determinant of dilation on that plane.
-/

open MeasureTheory Metric Set

namespace EuclideanSpace

/-- **Surface measure on a Euclidean sphere.** For $s>0$, the area measure on $S_s$ is the
pushforward under $u\mapsto su$ of $|\det(sI_{u^\perp})|\,d\sigma(u)$, where $d\sigma$ is
Euclidean polar measure on the unit sphere and $u^\perp$ is its tangent plane at $u$. -/
@[expose] public noncomputable def sphereAreaMeasure (n : ℕ) (s : ℝ) (hs : 0 < s) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) s) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity fun u ↦
    ENNReal.ofReal |LinearMap.det (s • LinearMap.id : Module.End ℝ (ℝ ∙ u.val)ᗮ)|).map
      fun u ↦ ⟨s • u.val, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp u.property, mul_one])⟩

private theorem sphereAreaMeasure_mass {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    (sphereAreaMeasure n s hs).real univ =
      s ^ (n - 1) * (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real univ := by
  let hdim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1) :=
    ⟨by simpa using (Nat.sub_add_cancel (show 1 ≤ n by omega)).symm⟩
  have jacobian (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      |LinearMap.det (s • LinearMap.id : Module.End ℝ (ℝ ∙ u.val)ᗮ)| = s ^ (n - 1) := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one,
      Submodule.finrank_orthogonal_span_singleton (n := n - 1)
        (ne_of_mem_sphere u.property one_ne_zero), abs_of_nonneg (pow_nonneg hs.le _)]
  delta sphereAreaMeasure
  rw [measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [jacobian, withDensity_const, preimage_univ, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _), measureReal_def]

/-- **Sphere area in terms of unit ball volume.** Let $n\ge 2$ and $s>0$. If $A_n(s)$ is the
surface area of the sphere of radius $s$ centered at the origin in $\mathbb R^n$, and $v_n$ is
the volume of the open unit ball, then $A_n(s)=s^{n-1}A_n(1)=n v_n s^{n-1}$.

Source: [J. Kinnunen, *Partial Differential Equations* (2025, §4.5, Remark 4.23,
p. 116)][kinnunen2025pde]. -/
public theorem sphereArea_eq_unitBallVolume {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    (sphereAreaMeasure n s hs).real univ =
        s ^ (n - 1) * (sphereAreaMeasure n 1 one_pos).real univ ∧
      (sphereAreaMeasure n s hs).real univ =
        n * EuclideanLaplacian.unitBallVolume n * s ^ (n - 1) := by
  rw [sphereAreaMeasure_mass hn hs, sphereAreaMeasure_mass hn one_pos, one_pow, one_mul,
    Measure.toSphere_real_apply_univ]
  delta EuclideanLaplacian.unitBallVolume
  simp [mul_comm]

end EuclideanSpace
