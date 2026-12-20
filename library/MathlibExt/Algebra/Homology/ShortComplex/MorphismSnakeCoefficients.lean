/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeNaturality
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Coefficient actions on row-morphism kernel and cokernel defects

Two coefficient-ring actions on the source and target rows that commute with a
row morphism induce native maps on its kernel and cokernel rows. Their addition
and multiplication laws retain the original coefficient order; multiplication of
endomorphisms corresponds to reversed categorical composition. The connecting
map intertwines the third kernel and first cokernel component actions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uB

private lemma coefficientEnd_zero {D : Type*} [Category* D] [Preadditive D]
    {B : Type uB} [Ring B] {X : D} (ρ : B →+* End X) :
    (ρ 0).asHom = 0 := by
  rw [map_zero]
  exact (End.addEquiv (X := X)).map_zero

private lemma coefficientEnd_one {D : Type*} [Category* D] [Preadditive D]
    {B : Type uB} [Ring B] {X : D} (ρ : B →+* End X) :
    (ρ 1).asHom = 𝟙 X := by
  rw [map_one]
  rfl

private lemma coefficientEnd_add {D : Type*} [Category* D] [Preadditive D]
    {B : Type uB} [Ring B] {X : D} (ρ : B →+* End X) (a b : B) :
    (ρ (a + b)).asHom = (ρ a).asHom + (ρ b).asHom :=
  (congrArg End.asHom (ρ.map_add a b)).trans
    ((End.addEquiv (X := X)).map_add (ρ a) (ρ b))

private lemma coefficientEnd_mul {D : Type*} [Category* D] [Preadditive D]
    {B : Type uB} [Ring B] {X : D} (ρ : B →+* End X) (a b : B) :
    (ρ (a * b)).asHom = (ρ b).asHom ≫ (ρ a).asHom := by
  rw [map_mul, End.mul_asHom]

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {B : Type uB} [Ring B] {S T : ShortComplex C} (φ : S ⟶ T)
variable (θS : B →+* End S) (θT : B →+* End T)
variable (hθ : ∀ b, (θS b).asHom ≫ φ = φ ≫ (θT b).asHom)

/-- A commuting coefficient operator acts by the native map on the kernel row. -/
def morphismSnakeKernelCoefficientMap (b : B) : kernel φ ⟶ kernel φ :=
  kernel.map φ φ ((θS b).asHom) ((θT b).asHom) ((hθ b).symm)

/-- A commuting coefficient operator acts by the native map on the cokernel row. -/
def morphismSnakeCokernelCoefficientMap (b : B) : cokernel φ ⟶ cokernel φ :=
  cokernel.map φ φ ((θS b).asHom) ((θT b).asHom) ((hθ b).symm)

/-- The kernel coefficient map retains the original inclusion characteristic. -/
@[reassoc] theorem morphismSnakeKernelCoefficientMap_ι (b : B) :
    morphismSnakeKernelCoefficientMap φ θS θT hθ b ≫ kernel.ι φ =
      kernel.ι φ ≫ (θS b).asHom := by
  simp only [morphismSnakeKernelCoefficientMap, kernel.map, kernel.lift_ι]

/-- The cokernel coefficient map retains the original projection characteristic. -/
@[reassoc] theorem morphismSnakeCokernelCoefficientMap_π (b : B) :
    cokernel.π φ ≫ morphismSnakeCokernelCoefficientMap φ θS θT hθ b =
      (θT b).asHom ≫ cokernel.π φ := by
  simp only [morphismSnakeCokernelCoefficientMap, cokernel.map, cokernel.π_desc]

/-- Zero coefficients act by zero on the kernel row. -/
@[simp] theorem morphismSnakeKernelCoefficientMap_zero :
    morphismSnakeKernelCoefficientMap φ θS θT hθ 0 = 0 := by
  simp only [morphismSnakeKernelCoefficientMap, coefficientEnd_zero, kernel.map_zero]

/-- The coefficient unit acts by the identity on the kernel row. -/
@[simp] theorem morphismSnakeKernelCoefficientMap_one :
    morphismSnakeKernelCoefficientMap φ θS θT hθ 1 = 𝟙 (kernel φ) := by
  simp only [morphismSnakeKernelCoefficientMap, coefficientEnd_one, kernel.map_id]

/-- Addition of coefficients induces addition of kernel-row maps. -/
@[simp] theorem morphismSnakeKernelCoefficientMap_add (a b : B) :
    morphismSnakeKernelCoefficientMap φ θS θT hθ (a + b) =
      morphismSnakeKernelCoefficientMap φ θS θT hθ a +
        morphismSnakeKernelCoefficientMap φ θS θT hθ b := by
  apply (cancel_mono (kernel.ι φ)).1
  simp only [Preadditive.add_comp, morphismSnakeKernelCoefficientMap_ι,
    coefficientEnd_add, Preadditive.comp_add]

/-- Multiplication retains the coefficient order on the kernel row. -/
@[simp] theorem morphismSnakeKernelCoefficientMap_mul (a b : B) :
    morphismSnakeKernelCoefficientMap φ θS θT hθ (a * b) =
      morphismSnakeKernelCoefficientMap φ θS θT hθ b ≫
        morphismSnakeKernelCoefficientMap φ θS θT hθ a := by
  apply (cancel_mono (kernel.ι φ)).1
  simp only [Category.assoc, morphismSnakeKernelCoefficientMap_ι,
    morphismSnakeKernelCoefficientMap_ι_assoc, coefficientEnd_mul]

/-- Zero coefficients act by zero on the cokernel row. -/
@[simp] theorem morphismSnakeCokernelCoefficientMap_zero :
    morphismSnakeCokernelCoefficientMap φ θS θT hθ 0 = 0 := by
  simp only [morphismSnakeCokernelCoefficientMap, coefficientEnd_zero, cokernel.map_zero]

/-- The coefficient unit acts by the identity on the cokernel row. -/
@[simp] theorem morphismSnakeCokernelCoefficientMap_one :
    morphismSnakeCokernelCoefficientMap φ θS θT hθ 1 = 𝟙 (cokernel φ) := by
  simp only [morphismSnakeCokernelCoefficientMap, coefficientEnd_one, cokernel.map_id]

/-- Addition of coefficients induces addition of cokernel-row maps. -/
@[simp] theorem morphismSnakeCokernelCoefficientMap_add (a b : B) :
    morphismSnakeCokernelCoefficientMap φ θS θT hθ (a + b) =
      morphismSnakeCokernelCoefficientMap φ θS θT hθ a +
        morphismSnakeCokernelCoefficientMap φ θS θT hθ b := by
  apply (cancel_epi (cokernel.π φ)).1
  simp only [Preadditive.comp_add, morphismSnakeCokernelCoefficientMap_π,
    coefficientEnd_add, Preadditive.add_comp]

/-- Multiplication retains the coefficient order on the cokernel row. -/
@[simp] theorem morphismSnakeCokernelCoefficientMap_mul (a b : B) :
    morphismSnakeCokernelCoefficientMap φ θS θT hθ (a * b) =
      morphismSnakeCokernelCoefficientMap φ θS θT hθ b ≫
        morphismSnakeCokernelCoefficientMap φ θS θT hθ a := by
  apply (cancel_epi (cokernel.π φ)).1
  simp only [Category.assoc, morphismSnakeCokernelCoefficientMap_π,
    morphismSnakeCokernelCoefficientMap_π_assoc, coefficientEnd_mul]

variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

/-- The coefficient square acts on the full native Snake diagram. -/
def morphismSnakeCoefficient (b : B) :
    morphismSnakeInput φ hS hT ⟶ morphismSnakeInput φ hS hT :=
  morphismSnakeMap φ φ hS hT hS hT ((θS b).asHom) ((θT b).asHom) ((hθ b).symm)

/-- The connecting map intertwines the actual kernel and cokernel coefficient maps. -/
@[reassoc] theorem morphismSnakeδ_coefficient (b : B) :
    morphismSnakeδ φ hS hT ≫
        (morphismSnakeCokernelCoefficientMap φ θS θT hθ b).τ₁ =
      (morphismSnakeKernelCoefficientMap φ θS θT hθ b).τ₃ ≫
        morphismSnakeδ φ hS hT :=
  SnakeInput.naturality_δ (morphismSnakeCoefficient φ θS θT hθ hS hT b)

end CategoryTheory.ShortComplex
