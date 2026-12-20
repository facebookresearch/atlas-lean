/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeCoefficients

/-!
# Bundled coefficient actions on ordinary row defects

The native coefficient maps on the kernel and cokernel rows form unital ring
homomorphisms to their endomorphism rings. Their multiplication law uses the
categorical composition convention for endomorphisms. A coefficient unit therefore
acts invertibly on both defect rows, while the connecting map intertwines their
third and first components.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uB

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {B : Type uB} [Ring B] {S T : ShortComplex C} (φ : S ⟶ T)
variable (θS : B →+* End S) (θT : B →+* End T)
variable (hθ : ∀ b, (θS b).asHom ≫ φ = φ ≫ (θT b).asHom)

/-- The original coefficient ring acts on the canonical kernel row. -/
def morphismSnakeKernelCoefficientAction : B →+* End (kernel φ) where
  toFun b := End.of (morphismSnakeKernelCoefficientMap φ θS θT hθ b)
  map_one' := by
    apply (End.homEquiv (X := kernel φ)).injective
    change morphismSnakeKernelCoefficientMap φ θS θT hθ 1 = 𝟙 (kernel φ)
    exact morphismSnakeKernelCoefficientMap_one φ θS θT hθ
  map_mul' a b := by
    apply (End.homEquiv (X := kernel φ)).injective
    change morphismSnakeKernelCoefficientMap φ θS θT hθ (a * b) =
      morphismSnakeKernelCoefficientMap φ θS θT hθ b ≫
        morphismSnakeKernelCoefficientMap φ θS θT hθ a
    exact morphismSnakeKernelCoefficientMap_mul φ θS θT hθ a b
  map_zero' := by
    apply (End.homEquiv (X := kernel φ)).injective
    change morphismSnakeKernelCoefficientMap φ θS θT hθ 0 = 0
    exact morphismSnakeKernelCoefficientMap_zero φ θS θT hθ
  map_add' a b := by
    apply (End.homEquiv (X := kernel φ)).injective
    change morphismSnakeKernelCoefficientMap φ θS θT hθ (a + b) =
      morphismSnakeKernelCoefficientMap φ θS θT hθ a +
        morphismSnakeKernelCoefficientMap φ θS θT hθ b
    exact morphismSnakeKernelCoefficientMap_add φ θS θT hθ a b

/-- The original coefficient ring acts on the canonical cokernel row. -/
def morphismSnakeCokernelCoefficientAction : B →+* End (cokernel φ) where
  toFun b := End.of (morphismSnakeCokernelCoefficientMap φ θS θT hθ b)
  map_one' := by
    apply (End.homEquiv (X := cokernel φ)).injective
    change morphismSnakeCokernelCoefficientMap φ θS θT hθ 1 = 𝟙 (cokernel φ)
    exact morphismSnakeCokernelCoefficientMap_one φ θS θT hθ
  map_mul' a b := by
    apply (End.homEquiv (X := cokernel φ)).injective
    change morphismSnakeCokernelCoefficientMap φ θS θT hθ (a * b) =
      morphismSnakeCokernelCoefficientMap φ θS θT hθ b ≫
        morphismSnakeCokernelCoefficientMap φ θS θT hθ a
    exact morphismSnakeCokernelCoefficientMap_mul φ θS θT hθ a b
  map_zero' := by
    apply (End.homEquiv (X := cokernel φ)).injective
    change morphismSnakeCokernelCoefficientMap φ θS θT hθ 0 = 0
    exact morphismSnakeCokernelCoefficientMap_zero φ θS θT hθ
  map_add' a b := by
    apply (End.homEquiv (X := cokernel φ)).injective
    change morphismSnakeCokernelCoefficientMap φ θS θT hθ (a + b) =
      morphismSnakeCokernelCoefficientMap φ θS θT hθ a +
        morphismSnakeCokernelCoefficientMap φ θS θT hθ b
    exact morphismSnakeCokernelCoefficientMap_add φ θS θT hθ a b

/-- A primitive coefficient unit acts invertibly on the kernel row. -/
theorem morphismSnakeKernelCoefficientAction_isIso (b : B) (hb : IsUnit b) :
    IsIso ((morphismSnakeKernelCoefficientAction φ θS θT hθ b).asHom) :=
  (isUnit_iff_isIso _).1
    (hb.map ((morphismSnakeKernelCoefficientAction φ θS θT hθ).toMonoidHom))

/-- A primitive coefficient unit acts invertibly on the cokernel row. -/
theorem morphismSnakeCokernelCoefficientAction_isIso (b : B) (hb : IsUnit b) :
    IsIso ((morphismSnakeCokernelCoefficientAction φ θS θT hθ b).asHom) :=
  (isUnit_iff_isIso _).1
    (hb.map ((morphismSnakeCokernelCoefficientAction φ θS θT hθ).toMonoidHom))

variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

/-- The connecting map is linear for the two induced coefficient-ring actions. -/
@[reassoc] theorem morphismSnakeδ_coefficientAction (b : B) :
    morphismSnakeδ φ hS hT ≫
        (morphismSnakeCokernelCoefficientAction φ θS θT hθ b).asHom.τ₁ =
      (morphismSnakeKernelCoefficientAction φ θS θT hθ b).asHom.τ₃ ≫
        morphismSnakeδ φ hS hT :=
  morphismSnakeδ_coefficient φ θS θT hθ hS hT b

end CategoryTheory.ShortComplex
