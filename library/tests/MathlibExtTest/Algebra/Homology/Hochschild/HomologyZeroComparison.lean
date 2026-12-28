/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.HomologyZeroComparison

/-! The shared presentation comparison has no commuting-action or scalar-tower
premises. Face values describe actual maps in the supplied chain coordinates. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped TensorProduct Simplicial

universe u

namespace ModuleCat.Algebra.Hochschild.FaceValues.PublicApi

variable {k A M : Type u} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]

-- A commutator generator lies in the commutator submodule.
example (a : A) (m : M) :
    a • m - MulOpposite.op a • m ∈ Hochschild.commutatorSubmodule k A M :=
  Submodule.subset_span ⟨(a, m), rfl⟩

private def boundarySubmodule (k A M : Type u) [CommRing k] [Ring A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] : Submodule k M :=
  Submodule.span k (Set.range (fun p : A × M => MulOpposite.op p.1 • p.2 - p.1 • p.2))

omit [Algebra k A] in
private theorem boundarySubmodule_eq_commutatorSubmodule :
    boundarySubmodule k A M = Hochschild.commutatorSubmodule k A M := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, m⟩, rfl⟩
    change MulOpposite.op a • m - a • m ∈ Hochschild.commutatorSubmodule k A M
    simpa only [neg_sub] using
      (Hochschild.commutatorSubmodule k A M).neg_mem
        (Submodule.subset_span ⟨(a, m), rfl⟩ : _ ∈ Hochschild.commutatorSubmodule k A M)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, m⟩, rfl⟩
    change a • m - MulOpposite.op a • m ∈ boundarySubmodule k A M
    have h : MulOpposite.op a • m - a • m ∈ boundarySubmodule k A M :=
      Submodule.subset_span ⟨(a, m), rfl⟩
    simpa only [neg_sub] using (boundarySubmodule k A M).neg_mem h

variable (X : SimplicialObject (ModuleCat.{u} ℤ))
  (e₀ : X _⦋0⦌ ≅
    (ModuleCat.restrictScalars (Int.castRingHom k)).obj (ModuleCat.of k M))
  (e₁ : X _⦋1⦌ ≅
    (ModuleCat.restrictScalars (Int.castRingHom k)).obj
      (ModuleCat.of k (M ⊗[k] A)))
  (hRight : ∀ (m : M) (a : A),
    coordinateFace X e₀ e₁ 0 (m ⊗ₜ[k] a) = MulOpposite.op a • m)
  (hLeft : ∀ (m : M) (a : A),
    coordinateFace X e₀ e₁ 1 (m ⊗ₜ[k] a) = a • m)

include e₀ e₁ hRight hLeft

example : (AlternatingFaceMapComplex.obj X).homology 0 ≅
    (ModuleCat.restrictScalars (Int.castRingHom k)).obj
      (ModuleCat.of k (M ⧸ boundarySubmodule k A M)) := by
  have h := congrArg (fun p : Submodule k M =>
    (ModuleCat.restrictScalars (Int.castRingHom k)).obj (ModuleCat.of k (M ⧸ p)))
    (boundarySubmodule_eq_commutatorSubmodule (k := k) (A := A) (M := M))
  exact homologyZeroIso X e₀ e₁ hRight hLeft ≪≫ eqToIso h.symm

example : AlternatingFaceMapComplex.homologyZeroClass X ≫
    (homologyZeroIso X e₀ e₁ hRight hLeft).hom = quotientProjection (A := A) X e₀ :=
  homologyZeroIso_class X e₀ e₁ hRight hLeft

end ModuleCat.Algebra.Hochschild.FaceValues.PublicApi
