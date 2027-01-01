/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.RadialExtension
public import MathlibExt.Geometry.OctahedralWinding.TransverseMap
import MathlibExt.Geometry.OctahedralWinding.CompactInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Thickening a smoothly embedded sphere

Multiply the transverse vector determined by the radial derivative
and the differential of the norm by the signed change in radius.
Adding this term to the radial extension gives an invertible derivative
at each point of the unit sphere and a smooth inverse near its image.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

open scoped Manifold
open InscribedRegularOctahedronWanted

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- The transverse vector computed using the radial extension and the
differential of the norm, with both inputs in coordinates. -/
@[expose] public def crossDirection (f : Sphere2 → Space3) (x : Space3) : Coord 3 :=
  transverse ((fderiv ℝ (radial f) x).comp coords.symm.toContinuousLinearMap)
    ((fderiv ℝ norm x).comp coords.symm.toContinuousLinearMap)

/-- Offset the radial extension by the change in radius times the
transverse vector. -/
@[expose] public def tube (f : Sphere2 → Space3) (x : Space3) : Coord 3 :=
  radial f x + (‖x‖ - 1) • crossDirection f x

variable {f : Sphere2 → Space3}

/-- On the unit sphere, the thickening agrees with the given map
in coordinates. -/
@[simp] public lemma tube_unit (f : Sphere2 → Space3) (s : Sphere2) :
    tube f s = coords (f s) := by
  simp [tube, radial, norm_eq_of_mem_sphere]

private lemma cross_smooth (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (crossDirection f) x := by
  have hn : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hx
  exact smooth_transverse
    (((radial_smooth hf hx).fderiv_right (by simp)).clm_comp contDiffAt_const)
    ((hn.fderiv_right (by simp)).clm_comp contDiffAt_const)

/-- The thickening of a smooth embedding is smooth off the source origin. -/
public theorem tube_smooth (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {x : Space3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (tube f) x :=
  (radial_smooth hf hx).add
    (((contDiffAt_norm ℝ hx).sub contDiffAt_const).smul (cross_smooth hf hx))

/-- At a unit source point, the derivative of the thickening of a smooth
embedding is the radial derivative plus the transverse rank-one update. -/
public theorem tube_derivative (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) : fderiv ℝ (tube f) s = fderiv ℝ (radial f) s +
      (fderiv ℝ norm (s : Space3)).smulRight (crossDirection f s) := by
  have hs := ne_zero_of_mem_unit_sphere s
  have hd := ((radial_smooth hf hs).differentiableAt (by simp)).hasFDerivAt
  have hm := ((contDiffAt_norm ℝ hs).differentiableAt one_ne_zero).hasFDerivAt
  have hc := ((cross_smooth hf hs).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.add ((hm.sub_const 1).smul hc)).fderiv
  simpa only [norm_eq_of_mem_sphere, sub_self, zero_smul, zero_add] using! h

/-- At each unit vector the derivative of the thickening of a smooth
embedding is invertible by `transverse_bijective`. -/
public theorem tube_invertible (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) : (fderiv ℝ (tube f) s).IsInvertible := by
  let A := (fderiv ℝ (radial f) s).comp coords.symm.toContinuousLinearMap
  let u := (fderiv ℝ norm (s : Space3)).comp coords.symm.toContinuousLinearMap
  have ha : A (coords s) = 0 := by simp [A, radial_self hf]
  have hu : u (coords s) = 1 := by simp [u, norm_radial]
  have hk (v) (hv : A v = 0) : v = u v • coords s := by
    simpa [u] using congrArg coords (radial_kernel hf s (coords.symm v) hv)
  have h : Function.Bijective (fderiv ℝ (tube f) s) := by
    rw [tube_derivative hf]
    apply (Function.Bijective.of_comp_iff _ coords.symm.bijective).mp
    exact transverse_bijective A u _ ha hu hk
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

/-- The thickening of a smooth embedding has a smooth left inverse
on an open neighborhood of the unit sphere avoiding the origin.
Its image there is open, by `compact_inverse`. -/
public theorem tube_inverse (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ (U : Set Space3) (g : Coord 3 → Space3), IsOpen U ∧ Metric.sphere 0 1 ⊆ U ∧
      U ⊆ {0}ᶜ ∧ IsOpen (tube f '' U) ∧ LeftInvOn g (tube f) U ∧
      ∀ x ∈ U, ContDiffAt ℝ ∞ g (tube f x) := by
  apply compact_inverse (isCompact_sphere _ _) isClosed_singleton.isOpen_compl
  · exact fun x hx => ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : Sphere2)
  · exact fun _ hx => tube_smooth hf hx
  · intro x hx y hy he
    let s : Sphere2 := ⟨x, hx⟩
    let t : Sphere2 := ⟨y, hy⟩
    change tube f s = tube f t at he
    rw [tube_unit, tube_unit] at he
    exact congrArg Subtype.val (hf.isEmbedding.injective (coords.injective he))
  · exact fun x hx => tube_invertible hf ⟨x, hx⟩

end MathlibExt.Geometry.OctahedralWinding
