/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TensorKernelComparison
public import MathlibExt.Algebra.Homology.KernelComparisonCoefficientEnd

/-!
# Coefficient ring actions on tensor-kernel errors

A ring of operators on the tensor factor gives natural endomorphisms of
the independent-universe right tensor functor. Their induced action on
kernel-comparison cokernels retains the native kernel-map projection
formula. Multiplication keeps the category's reversed endomorphism order,
and no invertibility or flatness of the coefficient operators is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR uM uQ uB

namespace ModuleCat

variable {R : Type uR} [CommRing R] {B : Type uB} [Ring B]
  (Q : Type uQ) [AddCommGroup Q] [Module R Q] (θ : B →+* Module.End R Q)

local notation "T" => rightTensorFunctor (R := R) (uM := uM) Q

/-- Operators on the tensor factor form a ring action on the tensor coefficient functor. -/
def rightTensorCoefficientRepresentation : B →+* End T where
  toFun b := End.of (rightTensorCoefficientMap (uM := uM) Q (θ b))
  map_one' := by
    apply End.ext
    rw [map_one, rightTensorCoefficientMap_id]
  map_mul' a b := by
    apply End.ext
    rw [map_mul]
    exact rightTensorCoefficientMap_comp (uM := uM) Q (θ b) (θ a)
  map_zero' := by
    apply End.ext
    apply NatTrans.ext
    funext M
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro m q
    change TensorProduct.map LinearMap.id (θ 0) (m ⊗ₜ[R] q) = 0
    simp only [map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.zero_apply, TensorProduct.tmul_zero]
  map_add' a b := by
    apply End.ext
    apply NatTrans.ext
    funext M
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro m q
    change TensorProduct.map LinearMap.id (θ (a + b)) (m ⊗ₜ[R] q) =
      TensorProduct.map LinearMap.id (θ a) (m ⊗ₜ[R] q) +
        TensorProduct.map LinearMap.id (θ b) (m ⊗ₜ[R] q)
    simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.add_apply, TensorProduct.tmul_add]

/-- The coefficient-functor action has its original tensor-factor value. -/
theorem rightTensorCoefficientRepresentation_tmul (b : B) (M : ModuleCat.{uM} R)
    (m : M) (q : Q) :
    (rightTensorCoefficientRepresentation Q θ b).asHom.app M (m ⊗ₜ[R] q) =
      m ⊗ₜ[R] θ b q := rfl

/-- The tensor-factor ring acts on the comparison-cokernel functor. -/
def rightTensorKernelErrorRepresentation : B →+* End T.kernelComparisonCokernelFunctor :=
  T.kernelComparisonCoefficientRingHom.comp (rightTensorCoefficientRepresentation Q θ)

/-- The induced error action retains the kernel comparison's quotient projection. -/
@[reassoc]
theorem rightTensorKernelErrorRepresentation_π (b : B) (a : Arrow (ModuleCat.{uM} R)) :
    cokernel.π (kernelComparison a.hom T) ≫
        (rightTensorKernelErrorRepresentation (uM := uM) Q θ b).asHom.app a =
      kernel.map (T.map a.hom) (T.map a.hom)
          ((rightTensorCoefficientMap Q (θ b)).app a.left)
          ((rightTensorCoefficientMap Q (θ b)).app a.right)
          ((rightTensorCoefficientMap Q (θ b)).naturality a.hom) ≫
        cokernel.π (kernelComparison a.hom T) :=
  T.kernelComparisonCoefficientRingHom_π (rightTensorCoefficientRepresentation Q θ b) a

end ModuleCat
