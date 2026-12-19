/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GaloisTorsionPoints

/-! Tests for `MathlibExt.AlgebraicGeometry.GaloisTorsionPoints`. -/

open CategoryTheory MonoidalCategory AlgebraicGeometry MathlibExt.AlgebraicGeometry.AbelianSchemes
open MathlibExt.AlgebraicGeometry.GeometricAdicGaloisOperators

namespace GaloisTorsionPointsTest

#check @galoisPointEquiv
#check @galoisTorsionEquiv
#check @mulRight_comp_multiplication

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] (A : AbelianScheme (Spec (.of k)))

attribute [local instance] Functor.monObjObj

local notation "A_[" n "]" => AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
  AbelianScheme.model (AbelianScheme.baseChange A (fieldMap k K)))) n

open CategoryTheory.MonObj in
/-- `σ` and then `σ⁻¹` fix an `n`-torsion point, through the action `s`. -/
example (σ : K ≃ₐ[k] K) (n : ℤ) (b : A_[n]) :
    (galoisTorsionEquiv K A σ n).symm (galoisTorsionEquiv K A σ n b) = b :=
  (galoisTorsionEquiv K A σ n).symm_apply_apply b

/-- `galoisPointEquiv` is Galois conjugation of points, `b ↦ σb`. -/
example (σ : K ≃ₐ[k] K) (b : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model) :
    galoisPointEquiv K A σ b = galoisConjugatePoint K A σ b :=
  rfl

open CategoryTheory.MonObj in
/-- The action `s` on an `n`-torsion point is Galois conjugation of the underlying `K`-point. -/
example (σ : K ≃ₐ[k] K) (n : ℤ) (b : A_[n]) :
    (galoisTorsionEquiv K A σ n b : Additive (𝟙_ (Over (Spec (.of K))) ⟶
        (A.baseChange (fieldMap k K)).model)).toMul =
      galoisConjugatePoint K A σ (b : Additive (𝟙_ (Over (Spec (.of K))) ⟶
        (A.baseChange (fieldMap k K)).model)).toMul :=
  galoisTorsionEquiv_apply K A σ n b

open CategoryTheory.MonObj in
/-- The inverse of the action `s` on an `n`-torsion point is Galois conjugation by `σ⁻¹` of the
underlying `K`-point. -/
example (σ : K ≃ₐ[k] K) (n : ℤ) (b : A_[n]) :
    ((galoisTorsionEquiv K A σ n).symm b : Additive (𝟙_ (Over (Spec (.of K))) ⟶
        (A.baseChange (fieldMap k K)).model)).toMul =
      galoisConjugatePoint K A σ⁻¹ (b : Additive (𝟙_ (Over (Spec (.of K))) ⟶
        (A.baseChange (fieldMap k K)).model)).toMul :=
  rfl

open CategoryTheory.MonObj in
/-- Translating by an `n`-torsion point leaves the multiplication map unchanged. -/
example (n : ℤ) (a : 𝟙_ (Over (Spec (.of K))) ⟶ (A.baseChange (fieldMap k K)).model)
    (ha : Additive.ofMul a ∈ A_[n]) :
    (GrpObj.mulRight a).hom ≫ (A.baseChange (fieldMap k K)).multiplication n =
      (A.baseChange (fieldMap k K)).multiplication n :=
  mulRight_comp_multiplication K A n a ((Submodule.mem_torsionBy_iff _ _).1 ha)

end GaloisTorsionPointsTest
