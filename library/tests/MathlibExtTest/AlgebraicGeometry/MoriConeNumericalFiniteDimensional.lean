/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.MoriConeNumericalFiniteDimensional

/-!
# Consequences of the finite-dimensionality of the space of numerical curve classes

The numerical class of every curve is a combination of the classes of finitely many fixed curves,
and linearly independent families of classes of curves are finite. The second statement is taken
over the rational numbers, where the field is not algebraically closed.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.NumericalCurveCones

namespace MathlibExtTest.AlgebraicGeometry.MoriConeNumericalFiniteDimensional

private theorem exists_finite_curves_span (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [IsProper X.hom] (n : ℕ)
    [SmoothOfRelativeDimension n X.hom] (projective : ProjectiveSpace.IsProjective X) :
    ∃ s : Finset (Curve X), ∀ C : Curve X, ∃ a : Curve X → ℝ,
      curveDegrees C = ∑ D ∈ s, a D • curveDegrees D := by
  have h := WantedExt.AlgebraicGeometry.MoriConeContractionWanted.numerical_finiteDimensional
    k X n projective
  obtain ⟨t, hts, ht⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp
    ((Submodule.fg_iff_finiteDimensional (N1 X)).mpr h)
  classical
  rw [← Set.image_univ] at hts
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hts
  refine ⟨s, fun C ↦ ?_⟩
  have hC : curveDegrees C ∈ Submodule.span ℝ (curveDegrees (X := X) '' s) := by
    rw [← Finset.coe_image, ← ht]
    exact Submodule.subset_span (Set.mem_range_self C)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).mp hC
  refine ⟨fun D ↦ if h : D ∈ s then a ⟨D, h⟩ else 0, ?_⟩
  rw [← ha, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun D _ ↦ by simp

private theorem finite_of_linearIndependent (X : Over (Spec (.of ℚ))) [IsIntegral X.left]
    [Smooth X.hom] (projective : ProjectiveSpace.IsProjective X) {ι : Type*} (C : ι → Curve X)
    (h : LinearIndependent ℝ fun i ↦ curveClass (C i)) : Finite ι :=
  have := finiteDimensional_N1 X projective
  h.finite

end MathlibExtTest.AlgebraicGeometry.MoriConeNumericalFiniteDimensional
