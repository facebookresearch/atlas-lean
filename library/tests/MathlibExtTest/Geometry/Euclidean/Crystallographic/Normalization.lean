/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Normalization

/-!
# Tests for the normalization of lattices and crystallographic groups

These examples check, in the plane, the maps scaling the orthogonal complement of a subspace: they
fix the subspace, scale its orthogonal complement, compose multiplicatively, change norms by at
most the factor and are inverted by the inverse factor. They compute the span of the unit vectors
of the standard lattice of the plane, check the conjugation of affine isometries by a linear
automorphism on translations, and apply the normalization of discrete lattices spanning the space
and of crystallographic groups.
-/

@[expose] public section

open Module Submodule Submodule.IsFullScale AffineIsometryEquiv

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.Normalization

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- Scaling the orthogonal complement of a line fixes the line.
example (v : E²) (t : ℝ) : (ℝ ∙ v).orthogonalScaling t v = v :=
  Submodule.orthogonalScaling_of_mem _ t (Submodule.mem_span_singleton_self v)

-- It multiplies vectors orthogonal to the line by `t`.
example (v w : E²) (hw : w ∈ (ℝ ∙ v)ᗮ) (t : ℝ) : (ℝ ∙ v).orthogonalScaling t w = t • w := by
  rw [Submodule.orthogonalScaling_apply, (Submodule.starProjection_apply_eq_zero_iff _).2 hw,
    zero_add, sub_zero]

-- These maps compose multiplicatively, and the scaling by `1` is the identity.
example (U : Submodule ℝ E²) (s t : ℝ) (x : E²) :
    U.orthogonalScaling s (U.orthogonalScaling t x) = U.orthogonalScaling (s * t) x ∧
      U.orthogonalScaling 1 x = x :=
  ⟨U.orthogonalScaling_orthogonalScaling s t x, U.orthogonalScaling_one x⟩

-- Scaling by `t ∈ [0, 1]` shrinks norms by at most the factor `t`.
example (U : Submodule ℝ E²) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : E²) :
    t * ‖x‖ ≤ ‖U.orthogonalScaling t x‖ ∧ ‖U.orthogonalScaling t x‖ ≤ ‖x‖ := by
  refine ⟨U.mul_norm_le_norm_orthogonalScaling ht₀ ht₁ x, ?_⟩
  have := U.norm_orthogonalScaling_mono ht₀ ht₁ x
  rwa [Submodule.orthogonalScaling_one] at this

-- For `t ≠ 0`, the inverse of the scaling by `t` is the scaling by `t⁻¹`.
example (U : Submodule ℝ E²) {t : ℝ} (ht : t ≠ 0) (x : E²) :
    (U.orthogonalScalingEquiv ht).symm x = U.orthogonalScaling t⁻¹ x :=
  rfl

-- A unit vector of a lattice lies in the span of its unit vectors.
example (L : Submodule ℤ E²) {v : E²} (hv : v ∈ L) (hv1 : ‖v‖ = 1) : v ∈ unitSpan L :=
  subset_span ⟨hv, hv1⟩

-- The unit vectors of the standard lattice of the plane span the plane.
example : unitSpan (span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq]
  refine span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine subset_span ⟨subset_span ⟨i, ?_⟩, ?_⟩
  · simp
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Conjugating by a linear automorphism `T` sends the translation by `v` to the translation by
-- `T v`, keeps linear parts, and conjugating by the identity changes nothing.
example (T : E ≃ₗ[ℝ] E) (v : E) : conjLinear T (constVAdd ℝ E v) = constVAdd ℝ E (T v) :=
  conjLinear_constVAdd T v

example (T : E ≃ₗ[ℝ] E) (f : E ≃ᵃⁱ[ℝ] E) :
    (conjLinear T f).linearIsometryEquiv = f.linearIsometryEquiv :=
  linearIsometryEquiv_conjLinear T f

example (f : E ≃ᵃⁱ[ℝ] E) : conjLinear (LinearEquiv.refl ℝ E) f = f := by
  ext x
  rw [conjLinear_apply, LinearEquiv.refl_apply, ← apply_eq_add]

-- `conjLinearHom` sends a translation of `Γ` by `v` to the translation by `T v`.
example (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (T : E ≃ₗ[ℝ] E)
    (hT : ∀ A ∈ pointGroup Γ, ∀ x, T (A x) = A (T x)) (v : E) (hv : constVAdd ℝ E v ∈ Γ) :
    conjLinearHom T hT ⟨constVAdd ℝ E v, hv⟩ = constVAdd ℝ E (T v) :=
  conjLinear_constVAdd T v

-- Normalization of a discrete lattice preserved by a set of linear isometries.
example (L : Submodule ℤ E) [DiscreteTopology L] (P : Set (E ≃ₗᵢ[ℝ] E))
    (hP : ∀ A ∈ P, ∀ v ∈ L, A v ∈ L) (hspan : span ℝ (L : Set E) = ⊤) :
    ∃ T : E ≃ₗ[ℝ] E, (∀ A ∈ P, ∀ x, T (A x) = A (T x)) ∧ (∀ v ∈ L, v ≠ 0 → 1 ≤ ‖T v‖) ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, (∃ v ∈ L, T v = u i) ∧ ‖u i‖ = 1 :=
  exists_linearEquiv_normalized_of_discreteTopology P hP hspan

-- Normalization of a crystallographic group.
example (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) (hΓ : IsCrystallographic Γ) :
    ∃ Γ' : Subgroup (E ≃ᵃⁱ[ℝ] E), IsCrystallographic Γ' ∧ Nonempty (Γ ≃* Γ') ∧
      (translationLattice Γ').IsFullScale ∧
      ∃ u : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, u i ∈ translationLattice Γ' ∧ ‖u i‖ = 1 :=
  hΓ.exists_normalized

end MathlibExtTest.Geometry.Euclidean.Crystallographic.Normalization
