/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Inversion.Mobius

/-!
# Tests for Möbius transformations of a one-point compactification
-/

@[expose] public section

open MathlibExt.Geometry.Mobius
open scoped OnePoint RealInnerProductSpace

namespace MathlibExtTest.Geometry.Euclidean.Inversion.Mobius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Points fixed by Mathlib's inversion in a sphere of positive radius are those on the sphere.
example (a x : E) {r : ℝ} (hr : 0 < r) (hx : x ≠ a) :
    EuclideanGeometry.inversion a r x = x ↔ x ∈ Metric.sphere a r :=
  inversion_eq_self_iff hr hx

-- The reflection defined here is Mathlib's affine reflection in the corresponding hyperplane.
example (a : E) (t : ℝ) (ha : ‖a‖ = 1) (x : E) :
    letI : (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ).direction.HasOrthogonalProjection := by
      rw [AffineSubspace.direction_mk']; infer_instance
    planeReflection a t x =
      EuclideanGeometry.reflection (AffineSubspace.mk' (t • a) (ℝ ∙ a)ᗮ) x :=
  planeReflection_eq_reflection ha t x

-- Reflections and inversions are Möbius, and so are their composites.
example (a : E) (t : ℝ) (ha : ‖a‖ = 1) : IsMobius (extendedPlaneReflection a t) :=
  IsMobius.plane a t ha

example (a : E) (r : ℝ) (hr : 0 < r) : IsMobius (extendedInversion a r) :=
  IsMobius.sphere a r hr

example (a : E) (t r : ℝ) (ha : ‖a‖ = 1) (hr : 0 < r) :
    IsMobius (extendedPlaneReflection a t ∘ extendedInversion a r) :=
  IsMobius.comp (IsMobius.plane a t ha) (IsMobius.sphere a r hr)

-- Möbius transformations are bijective and have Möbius inverses.
example {f : OnePoint E → OnePoint E} (hf : IsMobius f) : Function.Bijective f :=
  hf.bijective

example {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    ∃ g, IsMobius g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f :=
  hf.exists_inverse

-- The extended inversion exchanges the centre with the point at infinity.
example (a : E) (r : ℝ) : extendedInversion a r ∞ = (a : OnePoint E) := rfl

example (a : E) (r : ℝ) : extendedInversion a r (a : OnePoint E) = ∞ := by
  simp

-- Away from the centre it is Mathlib's inversion: the unit inversion sends `2 • v` to `(1/2) • v`
-- for a unit vector `v`.
example (v : E) (hv : ‖v‖ = 1) :
    extendedInversion (0 : E) 1 (((2 : ℝ) • v : E) : OnePoint E) = (((1 / 2 : ℝ) • v : E) :
      OnePoint E) := by
  have hv0 : (2 : ℝ) • v ≠ 0 := smul_ne_zero two_ne_zero (by rintro rfl; simp at hv)
  rw [extendedInversion_coe_of_ne 1 hv0]
  congr 1
  simp only [EuclideanGeometry.inversion, dist_zero_right, norm_smul, hv, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, smul_smul, Real.norm_eq_abs, abs_two]
  norm_num

-- Mathlib's inversion is conformal away from the centre, for any nonzero radius.
example (a x : E) {r : ℝ} (hr : r ≠ 0) (hx : x ≠ a) :
    ConformalAt (EuclideanGeometry.inversion a r) x :=
  conformalAt_inversion hr hx

-- A Möbius transformation of a finite-dimensional space is continuous, and a homeomorphism.
example [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E} (hf : IsMobius f) : Continuous f :=
  hf.continuous

noncomputable example [FiniteDimensional ℝ E] {f : OnePoint E → OnePoint E} (hf : IsMobius f) :
    OnePoint E ≃ₜ OnePoint E :=
  hf.homeomorph

-- A Euclidean sphere is a generalised sphere, and Möbius maps preserve them.
example (a : E) (r : ℝ) (hr : 0 < r) :
    IsCoefficientSphere (OnePoint.some '' Metric.sphere a r) :=
  ⟨1, a, ‖a‖ ^ 2 - r ^ 2, by nlinarith, (coefficientSphere_euclideanSphere a r hr).symm⟩

example {f : OnePoint E → OnePoint E} (hf : IsMobius f) {S : Set (OnePoint E)}
    (hS : IsCoefficientSphere S) : IsCoefficientSphere (f '' S) :=
  hf.preserves_coefficientSphere hS

example (S : Set (OnePoint E)) : IsCoefficientSphere S ↔ IsGeneralizedSphere S :=
  isCoefficientSphere_iff_generalizedSphere S

-- The four degenerate coefficient triples of the `coefficientSphere` docstring.
example : coefficientSphere (0 : ℝ) (0 : E) 0 = Set.univ := by
  ext z
  induction z using OnePoint.rec <;> simp [coefficientSphere, sphereEquation]

example : coefficientSphere (0 : ℝ) (0 : E) 1 = {∞} := by
  ext z
  induction z using OnePoint.rec <;> simp [coefficientSphere, sphereEquation]

example : coefficientSphere (1 : ℝ) (0 : E) 1 = ∅ := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [coefficientSphere]
  | coe x =>
    simp only [coefficientSphere, Set.mem_ofPred_eq, OnePoint.elim_some, sphereEquation,
      Set.mem_empty_iff_false, iff_false]
    simp only [inner_zero_left, mul_zero, sub_zero, one_mul]
    positivity

example : coefficientSphere (1 : ℝ) (0 : E) 0 = {((0 : E) : OnePoint E)} := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp [coefficientSphere]
  | coe x => simp [coefficientSphere, sphereEquation]

-- `{∞}` is a degenerate coefficient set, not a generalised sphere: it is neither a Euclidean
-- sphere of positive radius nor a hyperplane with `∞` adjoined.
example [Nontrivial E] : ¬ IsGeneralizedSphere ({∞} : Set (OnePoint E)) := by
  rintro (⟨a, r, hr, h⟩ | ⟨a, t, ha, h⟩)
  · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := a)).mpr hr.le
    have : (x : OnePoint E) ∈ ({∞} : Set (OnePoint E)) := h ▸ Set.mem_image_of_mem _ hx
    simp at this
  · have hmem : ((t • a : E) : OnePoint E) ∈ ({∞} : Set (OnePoint E)) := by
      rw [h]
      refine Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ?_)
      simp [hyperplane, inner_smul_right, ha]
    simp at hmem

-- A concrete image: the unit inversion maps a hyperplane through the origin, with `∞` adjoined,
-- onto itself.
example (a : E) :
    extendedInversion (0 : E) 1 '' insert ∞ (OnePoint.some '' hyperplane a 0) =
      insert ∞ (OnePoint.some '' hyperplane a 0) := by
  have h : insert ∞ (OnePoint.some '' hyperplane a 0) = coefficientSphere 0 a 0 := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [coefficientSphere]
    | coe x =>
      have := coefficientSphere_hyperplane a 0 x
      simp only [mul_zero] at this
      rw [this]
      simp [OnePoint.coe_injective.mem_set_image]
  rw [h, unitInversion_coefficientSphere_image]

-- Through the origin, the hyperplane reflection is the linear reflection in `(ℝ ∙ a)ᗮ`: here it
-- sends `a` to `-a`.
example {a : E} (ha : ‖a‖ = 1) : ((ℝ ∙ a)ᗮ.reflection : E → E) a = -a := by
  rw [reflection_orthogonal_apply_eq_planeReflection ha]
  simp [planeReflection, ha]
  module

end MathlibExtTest.Geometry.Euclidean.Inversion.Mobius
