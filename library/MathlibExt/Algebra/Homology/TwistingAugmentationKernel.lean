/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomComplexKernelLift
public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import MathlibExt.CategoryTheory.Monoidal.KernelMultiplication

/-!
# Nonunital convolution in an augmentation kernel

The kernel of a dg algebra augmentation receives multiplication from the two
original kernel inclusions and the ambient multiplication. Its convolution
uses the original coalgebra coproduct. The inclusion preserves that product.

A homogeneous cochain annihilated by the augmentation lifts uniquely to this
kernel. Its coaugmentation and Maurer–Cartan equations lift through the same
monic inclusion. The kernel is used without a unit or a monoid instance.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

universe uR

variable {R : Type uR} [CommRing R]
variable {C A : CochainComplex (ModuleCat R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ (X Y Z : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]
/-- The native tensor of integer cochain modules is additive in both variables under the
original graded tensor hypotheses. This is used locally, with no extra public typeclass. -/
theorem moduleCochainMonoidalPreadditive :
    MonoidalPreadditive (CochainComplex (ModuleCat R) ℤ) := by
  refine
    { whiskerLeft_zero := ?_
      zero_whiskerRight := ?_
      whiskerLeft_add := ?_
      add_whiskerRight := ?_ }
  · intro X Y Z
    change HomologicalComplex.tensorHom (𝟙 X) (0 : Y ⟶ Z) = 0
    apply HomComplex.Cochain.ofHom_injective
    simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_zero,
      HomComplex.Cochain.tensor_zero_right]
  · intro X Y Z
    change HomologicalComplex.tensorHom (0 : Y ⟶ Z) (𝟙 X) = 0
    apply HomComplex.Cochain.ofHom_injective
    simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_zero,
      HomComplex.Cochain.tensor_zero_left]
  · intro X Y Z f g
    change HomologicalComplex.tensorHom (𝟙 X) (f + g) =
      HomologicalComplex.tensorHom (𝟙 X) f + HomologicalComplex.tensorHom (𝟙 X) g
    apply HomComplex.Cochain.ofHom_injective
    simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
    exact HomComplex.Cochain.tensor_add_right (HomComplex.Cochain.ofHom (𝟙 X))
      (HomComplex.Cochain.ofHom f) (HomComplex.Cochain.ofHom g)
  · intro X Y Z f g
    change HomologicalComplex.tensorHom (f + g) (𝟙 X) =
      HomologicalComplex.tensorHom f (𝟙 X) + HomologicalComplex.tensorHom g (𝟙 X)
    apply HomComplex.Cochain.ofHom_injective
    simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
    exact HomComplex.Cochain.tensor_add_left (HomComplex.Cochain.ofHom f)
      (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom (𝟙 X))

variable [MonObj A] [ComonObj C]

/-- For an actual monoid augmentation ε, lift the product of two kernel inclusions to its
native kernel. The multiplication is a complex map; it requires no unit in the kernel. -/
def augmentationKernelMul
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε] :
    kernel ε ⊗ kernel ε ⟶ kernel ε :=
  letI := moduleCochainMonoidalPreadditive (R := R)
  CategoryTheory.MonoidalCategory.kernelMul ε (IsMonHom.mul_hom ε)

/-- The induced kernel multiplication is computed using the original ambient product. -/
@[reassoc (attr := simp)]
theorem augmentationKernelMul_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε] :
    augmentationKernelMul ε ≫ kernel.ι ε =
      ((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ≫ MonObj.mul (X := A) := by
  letI := moduleCochainMonoidalPreadditive (R := R)
  exact CategoryTheory.MonoidalCategory.kernelMul_ι ε (IsMonHom.mul_hom ε)

/-- Convolution of arbitrary integer-degree cochains with values in the augmentation kernel,
using its induced multiplication and the original coproduct of C. -/
def augmentationKernelConv
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    {m n : ℤ} (f : HomComplex.Cochain C (kernel ε) m)
    (g : HomComplex.Cochain C (kernel ε) n) : HomComplex.Cochain C (kernel ε) (m + n) :=
  ((HomComplex.Cochain.ofHom (ComonObj.comul (X := C))).comp
    (HomComplex.Cochain.tensor f g) (zero_add (m + n))).comp
    (HomComplex.Cochain.ofHom (augmentationKernelMul ε)) (add_zero (m + n))

/-- The kernel inclusion intertwines the induced convolution with the original ambient
convolution, with the same integer tensor signs and no unit condition on the inclusion. -/
theorem augmentationKernelConv_comp_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    {m n : ℤ} (f : HomComplex.Cochain C (kernel ε) m)
    (g : HomComplex.Cochain C (kernel ε) n) :
    (augmentationKernelConv ε f g).comp (HomComplex.Cochain.ofHom (kernel.ι ε))
        (add_zero (m + n)) =
      conv (f.comp (HomComplex.Cochain.ofHom (kernel.ι ε)) (add_zero m))
        (g.comp (HomComplex.Cochain.ofHom (kernel.ι ε)) (add_zero n)) := by
  have hmul_ofHom :
      (HomComplex.Cochain.ofHom (augmentationKernelMul ε)).comp
          (HomComplex.Cochain.ofHom (kernel.ι ε)) (zero_add 0) =
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom (kernel.ι ε) (kernel.ι ε))).comp
          (HomComplex.Cochain.ofHom (MonObj.mul (X := A))) (zero_add 0) := by
    have hMul : augmentationKernelMul ε ≫ kernel.ι ε =
        HomologicalComplex.tensorHom (kernel.ι ε) (kernel.ι ε) ≫ MonObj.mul (X := A) := by
      change augmentationKernelMul ε ≫ kernel.ι ε =
        ((kernel.ι ε) ⊗ₘ (kernel.ι ε)) ≫ MonObj.mul (X := A)
      exact augmentationKernelMul_ι ε
    have h := congrArg HomComplex.Cochain.ofHom hMul
    rw [HomComplex.Cochain.ofHom_comp, HomComplex.Cochain.ofHom_comp] at h
    exact h
  unfold augmentationKernelConv conv
  simp only [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
  rw [hmul_ofHom, ← HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    HomComplex.Cochain.tensor_comp_ofHom_tensorHom]

/-- A degree-one cochain annihilated by the augmentation and vanishing on the coaugmentation
lifts to a kernel cochain still vanishing on the coaugmentation. -/
theorem augmentationKernelLift_coaug
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (τ : HomComplex.Cochain C A 1)
    (hAug : τ.comp (HomComplex.Cochain.ofHom ε) (add_zero 1) = 0)
    (hCoaug : (HomComplex.Cochain.ofHom η).comp τ (zero_add 1) = 0) :
    (HomComplex.Cochain.ofHom η).comp
      (HomComplex.Cochain.liftKernel ε τ hAug) (zero_add 1) = 0 := by
  apply HomComplex.Cochain.comp_ofHom_kernel_injective ε
  dsimp only
  rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.liftKernel_comp_ι, HomComplex.Cochain.zero_comp]
  exact hCoaug

/-- The original Maurer–Cartan equation holds for the induced nonunital kernel
convolution after lifting the cochain through the augmentation kernel. -/
theorem augmentationKernelLift_isMC
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε]
    (τ : HomComplex.Cochain C A 1)
    (hAug : τ.comp (HomComplex.Cochain.ofHom ε) (add_zero 1) = 0)
    (hMC : HomComplex.δ 1 (1 + 1) τ + conv τ τ = 0) :
    HomComplex.δ 1 (1 + 1) (HomComplex.Cochain.liftKernel ε τ hAug) +
      augmentationKernelConv ε (HomComplex.Cochain.liftKernel ε τ hAug)
        (HomComplex.Cochain.liftKernel ε τ hAug) = 0 := by
  apply HomComplex.Cochain.comp_ofHom_kernel_injective ε
  dsimp only
  rw [HomComplex.Cochain.add_comp, HomComplex.Cochain.zero_comp,
    ← HomComplex.δ_comp_ofHom, augmentationKernelConv_comp_ι,
    HomComplex.Cochain.liftKernel_comp_ι]
  exact hMC

end CochainComplex
