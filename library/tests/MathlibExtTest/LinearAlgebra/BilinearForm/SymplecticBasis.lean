/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.QuadraticForm.HalfDimensionalTotallyIsotropic
public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis

@[expose] public section

open Module Submodule
open LinearMap (BilinForm)
open LinearMap.BilinForm

namespace MathlibExtTest.LinearAlgebra.BilinearForm.SymplecticBasis

/-- The standard basis of `(Fin n ⊕ Fin n) → K`. -/
noncomputable abbrev stdBasis (K : Type*) [CommRing K] (n : ℕ) :
    Basis (Fin n ⊕ Fin n) K (Fin n ⊕ Fin n → K) :=
  Pi.basisFun K (Fin n ⊕ Fin n)

/-- The standard symplectic form of `stdBasis ℚ n`. -/
noncomputable abbrev ω (n : ℕ) : BilinForm ℚ (Fin n ⊕ Fin n → ℚ) :=
  standardSymplecticForm (stdBasis ℚ n)

theorem isAlt_ω (n : ℕ) : (ω n).IsAlt := isAlt_standardSymplecticForm _

theorem isSymplecticBasis_ω (n : ℕ) : (ω n).IsSymplecticBasis (stdBasis ℚ n) :=
  isSymplecticBasis_standardSymplecticForm _

-- The standard form of the standard basis of `ℚ²ⁿ` is the usual coordinate formula.
example (n : ℕ) (v w : Fin n ⊕ Fin n → ℚ) :
    ω n v w = ∑ i, (v (.inl i) * w (.inr i) - v (.inr i) * w (.inl i)) := by
  simp [standardSymplecticForm_apply]

-- It is nondegenerate.
example (n : ℕ) : (ω n).Nondegenerate := nondegenerate_standardSymplecticForm _

-- The construction works over any commutative ring, here `ℤ/4ℤ`.
example : (standardSymplecticForm (stdBasis (ZMod 4) 3)).Nondegenerate :=
  nondegenerate_standardSymplecticForm _

-- Pairing with basis vectors reads off coordinates.
example (n : ℕ) (v : Fin n ⊕ Fin n → ℚ) (j : Fin n) :
    ω n v (stdBasis ℚ n (.inl j)) = -v (.inr j) := by
  simpa using (isSymplecticBasis_ω n).apply_inl (isAlt_ω n) v j

-- Linear Darboux theorem: a nondegenerate alternating form has a symplectic basis indexed by
-- `Fin n ⊕ Fin n`, where `2 * n` is the dimension.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : BilinForm ℚ V)
    (hB : B.IsAlt) (hN : B.Nondegenerate) (h : finrank ℚ V = 4) :
    ∃ b : Basis (Fin 2 ⊕ Fin 2) ℚ V, B.IsSymplecticBasis b :=
  exists_isSymplecticBasis_of_finrank_eq hB hN h

-- Such a basis puts the form into standard form.
example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : BilinForm ℚ V)
    (hB : B.IsAlt) (hN : B.Nondegenerate) : B = standardSymplecticForm (symplecticBasis hB hN) :=
  (isSymplecticBasis_symplecticBasis hB hN).eq_standardSymplecticForm hB

-- Odd-dimensional spaces carry no nondegenerate alternating form.
example (B : BilinForm ℚ (Fin 3 → ℚ)) (hB : B.IsAlt) : ¬ B.Nondegenerate := fun hN => by
  have := hB.even_finrank hN
  simp at this
  exact absurd this (by decide)

-- Edge case: the zero space has an empty symplectic basis.
example (B : BilinForm ℚ (Fin 0 → ℚ)) (hB : B.IsAlt) (hN : B.Nondegenerate) :
    ∃ b : Basis (Fin 0 ⊕ Fin 0) ℚ (Fin 0 → ℚ), B.IsSymplecticBasis b :=
  exists_isSymplecticBasis_of_finrank_eq hB hN (by simp)

-- In dimension two, any nonzero multiple of the standard form is nondegenerate.
example (c : ℚ) (hc : c ≠ 0) : (c • ω 1).Nondegenerate := by
  have hB : (c • ω 1).IsAlt := by
    intro v
    simp [standardSymplecticForm_apply, mul_comm]
  refine hB.nondegenerate_of_finrank_eq_two ?_ (by simp)
  intro h
  have := LinearMap.congr_fun₂ h (stdBasis ℚ 1 (.inl 0)) (stdBasis ℚ 1 (.inr 0))
  simp [standardSymplecticForm_apply, hc] at this

-- The span of the first half of a symplectic basis is Lagrangian, hence of half dimension.
example (n : ℕ) : (ω n).IsLagrangian (span ℚ (Set.range (stdBasis ℚ n ∘ Sum.inl))) :=
  (isSymplecticBasis_ω n).isLagrangian_span_range_inl (isAlt_ω n)

example (n : ℕ) : 2 * finrank ℚ (span ℚ (Set.range (stdBasis ℚ n ∘ Sum.inl))) = 2 * n := by
  have h := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq
    (nondegenerate_standardSymplecticForm (stdBasis ℚ n))).mp
    ((isSymplecticBasis_ω n).isLagrangian_span_range_inl (isAlt_ω n))).2
  simpa [two_mul] using h

-- Totally isotropic subspaces of `ℚ⁴` with the standard form have dimension at most `2`.
example (W : Submodule ℚ (Fin 2 ⊕ Fin 2 → ℚ)) (hW : (ω 2).IsTotallyIsotropic W) :
    finrank ℚ W ≤ 2 := by
  have := hW.two_mul_finrank_le (nondegenerate_standardSymplecticForm _)
  simp at this
  omega

-- Total isotropy for `B` implies it for the quadratic map `x ↦ B x x`, but not conversely: for
-- the alternating form `ω 1` the whole plane is totally isotropic for the quadratic map only.
example (W : Submodule ℚ (Fin 1 ⊕ Fin 1 → ℚ)) (hW : (ω 1).IsTotallyIsotropic W) :
    (LinearMap.BilinMap.toQuadraticMap (ω 1)).IsTotallyIsotropic W := fun x hx => by
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  exact isTotallyIsotropic_iff.mp hW x hx x hx

example : (LinearMap.BilinMap.toQuadraticMap (ω 1)).IsTotallyIsotropic ⊤ ∧
    ¬ (ω 1).IsTotallyIsotropic ⊤ := by
  refine ⟨fun x _ => by
    rw [LinearMap.BilinMap.toQuadraticMap_apply]; exact (isAlt_ω 1).self_eq_zero x, fun h => ?_⟩
  have := (isTotallyIsotropic_iff.mp h) (stdBasis ℚ 1 (.inl 0)) trivial (stdBasis ℚ 1 (.inr 0))
    trivial
  simp [standardSymplecticForm_apply] at this

-- A single pair `e₀, f₀` spans a symplectic plane; `e₀, e₁` span a totally isotropic plane;
-- the span of `e₀, e₁, f₀` is coisotropic but not totally isotropic.
example : ((ω 2).restrict (span ℚ (stdBasis ℚ 2 '' {.inl 0, .inr 0}))).Nondegenerate := by
  rw [(isSymplecticBasis_ω 2).restrict_span_image_nondegenerate_iff (isAlt_ω 2)]
  simp

example : (ω 2).IsTotallyIsotropic (span ℚ (stdBasis ℚ 2 '' {.inl 0, .inl 1})) := by
  rw [(isSymplecticBasis_ω 2).isTotallyIsotropic_span_image_iff (isAlt_ω 2)]
  simp

example : (ω 2).IsCoisotropic (span ℚ (stdBasis ℚ 2 '' {.inl 0, .inl 1, .inr 0})) ∧
    ¬ (ω 2).IsTotallyIsotropic (span ℚ (stdBasis ℚ 2 '' {.inl 0, .inl 1, .inr 0})) := by
  rw [(isSymplecticBasis_ω 2).isCoisotropic_span_image_iff (isAlt_ω 2),
    (isSymplecticBasis_ω 2).isTotallyIsotropic_span_image_iff (isAlt_ω 2)]
  refine ⟨?_, by simp⟩
  rintro (i | i) <;> fin_cases i <;> simp

-- The span classification also holds over a nontrivial commutative ring such as `ℤ`.
example : (standardSymplecticForm (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1))).IsLagrangian
    (span ℤ (Set.range (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1) ∘ Sum.inl))) :=
  (isSymplecticBasis_standardSymplecticForm _).isLagrangian_span_range_inl
    (isAlt_standardSymplecticForm _)

-- In the standard basis, the matrix of the standard form is `-Matrix.J`.
example (n : ℕ) : BilinForm.toMatrix (stdBasis ℚ n) (ω n) = -Matrix.J (Fin n) ℚ :=
  toMatrix_standardSymplecticForm _

/-- Multiplication on `ZMod 2`, as a bilinear form. -/
noncomputable abbrev mulForm : BilinForm (ZMod 2) (ZMod 2) := LinearMap.mul (ZMod 2) (ZMod 2)

-- Skew-symmetry does not suffice in characteristic two: `mulForm` is skew-symmetric and
-- nondegenerate but not alternating, and the space has odd dimension, so it has no symplectic
-- basis.
example :
    (∀ x y, mulForm x y = -mulForm y x) ∧ mulForm.Nondegenerate ∧ ¬ mulForm.IsAlt ∧
      ¬ ∃ n, ∃ b : Basis (Fin n ⊕ Fin n) (ZMod 2) (ZMod 2), mulForm.IsSymplecticBasis b := by
  refine ⟨fun x y => ?_, ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩,
    fun h => by simpa using h 1, ?_⟩
  · rw [LinearMap.mul_apply', LinearMap.mul_apply', mul_comm, ZMod.neg_eq_self_mod_two]
  · rintro ⟨n, b, -⟩
    have := finrank_eq_card_basis b
    simp at this
    omega

/-- A non-standard alternating form on `ℚ²`, with matrix `!![0, 3; -3, 0]`. -/
noncomputable abbrev threeForm : BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' !![0, 3; -3, 0]

theorem isAlt_threeForm : threeForm.IsAlt := by
  intro v
  simp [threeForm, Matrix.toBilin'_apply, Fin.sum_univ_two]
  ring

theorem nondegenerate_threeForm : threeForm.Nondegenerate := by
  refine isAlt_threeForm.nondegenerate_of_finrank_eq_two (fun h => ?_) (by simp)
  have := LinearMap.congr_fun₂ h (Pi.single 0 1) (Pi.single 1 1)
  simp [threeForm, Matrix.toBilin'_apply, Fin.sum_univ_two] at this

-- It has a symplectic basis indexed by `Fin 1 ⊕ Fin 1`, in which its matrix is `-Matrix.J`.
example : ∃ b : Basis (Fin 1 ⊕ Fin 1) ℚ (Fin 2 → ℚ),
    threeForm.IsSymplecticBasis b ∧ BilinForm.toMatrix b threeForm = -Matrix.J (Fin 1) ℚ := by
  obtain ⟨b, hb⟩ := exists_isSymplecticBasis_of_finrank_eq isAlt_threeForm
    nondegenerate_threeForm (n := 1) (by simp)
  exact ⟨b, hb, hb.toMatrix_eq isAlt_threeForm⟩

end MathlibExtTest.LinearAlgebra.BilinearForm.SymplecticBasis
