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

public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import MathlibExt.LinearAlgebra.TensorProduct.SurjectiveScalarHom

/-!
# Product tensor comparison through a scalar quotient

Let R,S be commutative rings with surjective algebra map R→S, and let U,N_i be S-modules
with compatible restricted R-actions, indexed by an arbitrary type I. If U is finitely
generated projective over S, the R-linear product comparison U⊗_R(∏i N_i)→∏i(U⊗_R N_i)
is an isomorphism with pure value u⊗x↦(i↦u⊗x_i).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace TensorProduct

universe uR uS uI uN uU

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type uI} {U : Type uU} [AddCommGroup U] [Module R U] [Module S U]
  [IsScalarTower R S U] (N : ι → Type uN)
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module S (N i)]
  [∀ i, IsScalarTower R S (N i)]

/-- For commutative rings R,S with surjective algebra map R→S, compatible S- and R-actions on U,N_i,
arbitrary index I and U finitely generated projective over S, the R-linear product comparison
gives U⊗_R(∏i N_i)≃∏i(U⊗_R N_i). -/
def piRightFiniteFactorOfSurjectiveScalars
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) :
    U ⊗[R] (∀ i, N i) ≃ₗ[R] ∀ i, U ⊗[R] N i := by
  letI : CompatibleSMul R S U (∀ i, N i) :=
    CompatibleSMul.of_algebraMap_surjective _ _ h
  letI (i : ι) : CompatibleSMul R S U (N i) :=
    CompatibleSMul.of_algebraMap_surjective _ _ h
  exact TensorProduct.equivOfCompatibleSMul S R R U (∀ i, N i) ≪≫ₗ
    (piRightFiniteFactor S N U).restrictScalars R ≪≫ₗ
      LinearEquiv.piCongrRight (fun i => TensorProduct.equivOfCompatibleSMul R S R U (N i))

/-- For commutative rings R,S with surjective algebra map R→S, compatible S- and R-actions on U,N_i,
arbitrary I and U finitely generated projective over S, the scalar-quotient product equivalence
sends u⊗_R x to i↦u⊗_R x_i. -/
theorem piRightFiniteFactorOfSurjectiveScalars_tmul
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) (u : U) (x : ∀ i, N i) (i : ι) :
    piRightFiniteFactorOfSurjectiveScalars N h (u ⊗ₜ[R] x) i = u ⊗ₜ[R] x i := by
  simp [piRightFiniteFactorOfSurjectiveScalars, piRightFiniteFactor,
    TensorProduct.equivOfCompatibleSMul, TensorProduct.piRightHom_tmul]

/-- For commutative rings R,S with surjective algebra map R→S, compatible S- and R-actions on U,N_i,
arbitrary I and U finitely generated projective over S, the forward linear map of the
scalar-quotient product equivalence is Π_U(u⊗x)(i)=u⊗x_i. -/
theorem piRightFiniteFactorOfSurjectiveScalars_toLinearMap
    [Module.Finite S U] [Module.Projective S U]
    (h : Function.Surjective (algebraMap R S)) :
    (piRightFiniteFactorOfSurjectiveScalars N h).toLinearMap = piRightHom R R U N := by
  apply TensorProduct.ext'
  intro u x
  funext i
  change piRightFiniteFactorOfSurjectiveScalars N h (u ⊗ₜ[R] x) i =
    piRightHom R R U N (u ⊗ₜ[R] x) i
  rw [piRightFiniteFactorOfSurjectiveScalars_tmul, piRightHom_tmul]

end TensorProduct
