/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.InscribedRegularOctahedronSphere
public import MathlibExt.Geometry.OctahedralWinding.BoxWinding
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Tactic

/-!
# Radial extension of a sphere embedding

Normalize the source before applying the embedding and use ordinary
coordinates in the target. The derivative at a unit vector annihilates
that vector. Injectivity of the manifold derivative implies that there
are no other independent kernel directions.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

open scoped Manifold
open InscribedRegularOctahedronWanted

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

/-- Read the three Euclidean coordinates in the sup norm via
`PiLp.continuousLinearEquiv`. -/
@[expose] public def coords : Space3 ≃L[ℝ] Coord 3 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

/-- The first standard unit vector, used to choose a pole. -/
@[expose] public def north : Sphere2 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

open NormedSpace in
/-- Direction of a vector with the first coordinate vector as default at zero. -/
@[expose] public def direction (x : Space3) : Sphere2 := by
  classical
  exact if h : x ≠ 0 then ⟨NormedSpace.normalize x, by simp [h]⟩ else north

/-- The direction of a point of the sphere is that point, by
`NormedSpace.normalize_eq_self_of_norm_eq_one`. -/
@[simp] public theorem direction_unit (s : Sphere2) : direction s = s := by
  unfold direction
  rw [dite_eq_left (ne_zero_of_mem_unit_sphere s)]
  exact Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere s))

/-- Projection onto the sphere, viewed as a map of Euclidean spaces. -/
@[expose] public def project (x : Space3) : Space3 := direction x

private lemma project_eq {x : Space3} (hx : x ≠ 0) : project x = NormedSpace.normalize x := by
  simp [project, direction, hx]

/-- Away from zero, the direction map is smooth as a map into the sphere
by `ContMDiff.codRestrict_sphere` on the punctured space. -/
public theorem direction_smooth {x : Space3} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction x := by
  let U : TopologicalSpace.Opens Space3 := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have h : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => project y) := by
    intro y
    apply contMDiffAt_subtype_iff.mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    have hy : (y : Space3) ≠ 0 := y.property
    apply ContDiffAt.congr_of_eventuallyEq _ (show project =ᶠ[𝓝 (y : Space3)]
      NormedSpace.normalize from (eventually_ne_nhds hy).mono fun _ h => project_eq h)
    exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩) (f := direction)).mp
    (h.codRestrict_sphere (fun y => (direction y).property) _)

/-- Smoothness of the Euclidean projection away from the origin follows
from `contMDiff_coe_sphere` and smoothness of the direction. -/
public theorem project_smooth {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ project x :=
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiff_coe_sphere (n := 2) (direction x)).comp x (direction_smooth hx))

/-- The radial and projected components of a vector at a unit point
sum to the original vector. -/
public theorem project_split (s : Sphere2) (v : Space3) :
    fderiv ℝ project s v + fderiv ℝ norm (s : Space3) v • (s : Space3) = v := by
  have hs := ne_zero_of_mem_unit_sphere s
  have hd := ((contDiffAt_norm ℝ hs).differentiableAt one_ne_zero).hasFDerivAt.smul
    ((project_smooth hs).differentiableAt (by simp)).hasFDerivAt
  have he : ((norm : Space3 → ℝ) • project) = id := by
    ext x i
    by_cases hx : x = 0
    · simp [hx]
    simp [project_eq hx]
  rw [he] at hd
  have eq := congrArg (fun L : Space3 →L[ℝ] Space3 => L v) hd.fderiv.symm
  simpa [project, norm_eq_of_mem_sphere] using eq

/-- The differential of the norm has radial value one on the sphere,
by `DifferentiableAt.fderiv_norm_self`. -/
public lemma norm_radial (s : Sphere2) : fderiv ℝ norm (s : Space3) s = 1 :=
  ((contDiffAt_norm ℝ (ne_zero_of_mem_unit_sphere s)).differentiableAt
    one_ne_zero).fderiv_norm_self.trans (norm_eq_of_mem_sphere s)

/-- Radially constant extension in coordinates, with value at zero
given by the default direction. -/
@[expose] public def radial (f : Sphere2 → Space3) : Space3 → Coord 3 := coords ∘ f ∘ direction

variable {f : Sphere2 → Space3}

/-- A smooth embedding gives a smooth radial extension away from zero. -/
public theorem radial_smooth (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (radial f) x :=
  coords.contDiff.contDiffAt.comp x
    (contMDiffAt_iff_contDiffAt.mp ((hf.contMDiff _).comp x (direction_smooth hx)))

/-- At each unit source point the radial extension of a smooth embedding
annihilates the radial vector to first order. -/
public theorem radial_self (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (s : Sphere2) :
    fderiv ℝ (radial f) s s = 0 := by
  have hs := ne_zero_of_mem_unit_sphere s
  have hp : project s = s := by simp [project]
  have he : radial f ∘ project = radial f := by ext; simp [radial, project]
  have h := fderiv_comp (s : Space3)
    (show DifferentiableAt ℝ (radial f) (project s) by
      rw [hp]
      exact (radial_smooth hf hs).differentiableAt (by simp))
    ((project_smooth hs).differentiableAt (by simp))
  have hd : fderiv ℝ project s s = 0 := by simpa [norm_radial] using project_split s s
  rw [he, hp] at h
  conv_lhs => rw [h, ContinuousLinearMap.comp_apply, hd, map_zero]

/-- Every kernel vector of the radial extension at a unit point is a
multiple of that point. This uses `Manifold.IsImmersion.mfderiv_injective`
for the given smooth embedding. -/
public theorem radial_kernel (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) (v : Space3) (hv : fderiv ℝ (radial f) s v = 0) :
    v = fderiv ℝ norm (s : Space3) v • (s : Space3) := by
  have hs := direction_smooth (ne_zero_of_mem_unit_sphere s)
  have hd := hs.mdifferentiableAt (by simp)
  have hm := (hf.contMDiff (direction s)).mdifferentiableAt (by simp)
  have h := fderiv_comp (s : Space3) (coords.differentiableAt)
    ((contMDiffAt_iff_contDiffAt.mp ((hf.contMDiff _).comp _ hs)).differentiableAt (by simp))
  rw [radial, h, ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply] at hv
  have he : fderiv ℝ (f ∘ direction) s v = 0 := coords.injective (hv.trans (map_zero coords).symm)
  have h1 := mfderiv_comp (s : Space3) hm hd
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s : Space3)).symm v
  have h2 : mfderiv (𝓡 3) (𝓡 3) (f ∘ direction) s w = 0 := by
    simp [mfderiv_eq_fderiv, w, he]
  rw [h1, ContinuousLinearMap.comp_apply] at h2
  have h3 := hf.isImmersion.mfderiv_injective (by simp) (direction s) (h2.trans (map_zero _).symm)
  have h4 : mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : Sphere2 → Space3) ∘ direction) s w = 0 := by
    rw [mfderiv_comp _ ((contMDiff_coe_sphere (n := 2) _).mdifferentiableAt one_ne_zero) hd,
      ContinuousLinearMap.comp_apply, h3, map_zero]
  have hp : fderiv ℝ project s v = 0 := by
    simpa [mfderiv_eq_fderiv, w, show (Subtype.val : Sphere2 → Space3) ∘ direction =
      project from rfl] using h4
  simpa [hp] using (project_split s v).symm

end MathlibExt.Geometry.OctahedralWinding
