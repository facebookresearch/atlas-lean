/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Scalar extension of determinant tensor factors

The unit comparison is the right unitor, and base change distributes over tensor products.
For the dual, finite projectivity identifies `M* ⊗ S` with
`Hom_R(M, S)`, and extension of scalars identifies the latter with `Hom_S(S ⊗ M, S)`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open CategoryTheory
open MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
open scoped TensorProduct

private def dualComparison (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    S ⊗[R] Module.Dual R M ≃ₗ[S] Module.Dual S (S ⊗[R] M) := by
  let F := ((Algebra.linearMap R S).compRight (M := M) R).liftBaseChange S
  let e := (TensorProduct.comm R S (Module.Dual R M)).trans (dualTensorHomEquiv R M S)
  have h : F.restrictScalars R = e.toLinearMap := by
    apply TensorProduct.ext'
    intro s f
    apply LinearMap.ext
    intro v
    change s * algebraMap R S (f v) = (f v) • s
    rw [Algebra.smul_def, mul_comm]
  refine (LinearEquiv.ofBijective F ?_).trans (LinearMap.liftBaseChangeEquiv S)
  change Function.Bijective (F.restrictScalars R)
  rw [h]
  exact e.bijective

set_option backward.isDefEq.respectTransparency false in
/-- Normalize native scalar tensor, unit and finite-projective dual comparisons. -/
public def scalarTensorSources {R S : CommRingCat.{0}} (g : R ⟶ S) :
    ScalarTensorSources g := by
  letI := g.hom.toAlgebra
  refine
    { unit := (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso
      tensor := fun M N ↦ (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N).toModuleIso
      dual := fun M _ _ ↦ (dualComparison R S M).toModuleIso
      unit_normalized := ?_
      tensor_normalized := ?_
      dual_normalized := ?_ }
  · intro s r
    change r • (s * 1) = s * g.hom r
    rw [mul_one, Algebra.smul_def]
    exact mul_comm _ _
  · intro M N s m n
    rfl
  · intro M hF hP s t f v
    change (t * 1) * ((s * 1) * g.hom (f v)) = s * t * g.hom (f v)
    simp only [mul_one]
    ac_rfl

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
