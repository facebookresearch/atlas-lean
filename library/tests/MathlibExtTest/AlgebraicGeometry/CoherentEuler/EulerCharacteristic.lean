/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Finiteness
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for Euler characteristics

The Euler characteristic of the spectrum of an algebra over a field is `Module.finrank` of the
algebra: its dimension if this is finite, and zero otherwise. A reduced point counts once and a
double point twice. Without properness the cohomology of the structure sheaf can be
infinite-dimensional, as for the spectrum of a polynomial ring, whose Euler characteristic is
therefore zero by convention.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries

universe u

variable (K : Type u) [Field K] (A : Type u) [CommRing A] [Algebra K A]

/-- The structure morphism of the spectrum of a `K`-algebra. -/
abbrev specOver : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))

private theorem globalScalarMap_specOver (c : K) :
    (Scheme.ΓSpecIso (.of A)).hom (globalScalarMap (specOver K A) c) = algebraMap K A c := by
  have h := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of K)).inv c))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K A)))
  refine h.trans ?_
  simp

/-- The global functions on the spectrum of a `K`-algebra. -/
private def secSpecEquiv : Sec (specOver K A) (structureModule (Spec (.of A))) ≃ₗ[K] A where
  __ := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toAddEquiv
  map_smul' c s := by
    refine (map_mul (Scheme.ΓSpecIso (.of A)).hom.hom _ _).trans ?_
    rw [Algebra.smul_def]
    exact congrArg (· * _) (globalScalarMap_specOver K A c)

private theorem subsingleton_H_spec (n : ℕ) :
    Subsingleton (H (specOver K A) (structureModule (Spec (.of A))) (n + 1)) :=
  subsingleton_of_forall_eq 0 (AffineVanishing.acy_of_isAffineOpen _
    isQC_structureModule.isQuasicoherent (isAffineOpen_top (Spec (.of A))) (n + 1) (by omega))

/-- The Euler characteristic of the spectrum of a `K`-algebra `A` is `Module.finrank K A`: the
dimension of `A` if it is finite, and zero if `A` is infinite-dimensional
(`Module.finrank_of_infinite_dimensional`), for example for the polynomial ring `K[X]`. -/
theorem chi_spec : chi (specOver K A) (structureModule (Spec (.of A))) = Module.finrank K A := by
  have h : ∀ n ≥ 1, Subsingleton (H (specOver K A) (structureModule (Spec (.of A))) n) := by
    rintro (_ | n) hn
    · omega
    · exact subsingleton_H_spec K A n
  rw [chi_eq_sum h, Finset.sum_range_one, pow_zero, one_mul,
    ((H.zeroEquiv _ _).trans (secSpecEquiv K A)).finrank_eq]

-- A reduced point counts once.
example : chi (specOver K K) (structureModule (Spec (.of K))) = 1 := by
  rw [chi_spec, Module.finrank_self, Nat.cast_one]

-- A double point counts twice.
example : chi (specOver K (DualNumber K)) (structureModule (Spec (.of (DualNumber K)))) = 2 := by
  rw [chi_spec]
  have : Module.finrank K (DualNumber K) = 2 := by
    change Module.finrank K (K × K) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  rw [this]; rfl

-- Without properness the cohomology need not be finite-dimensional: the affine line.
example : ¬ FinCoh (specOver K (Polynomial K)) (structureModule (Spec (.of (Polynomial K)))) := by
  intro h
  have := h.1 0
  have : Module.Finite K (Polynomial K) :=
    Module.Finite.equiv ((H.zeroEquiv _ _).trans (secSpecEquiv K (Polynomial K)))
  exact Module.not_finite_of_infinite_basis (Polynomial.basisMonomials K) this

end MathlibExt.AlgebraicGeometry.ModulesCohomology
