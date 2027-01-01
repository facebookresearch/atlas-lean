/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelNaturality
public import MathlibExt.Algebra.Homology.TwistingAugmentationKernel
public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain

/-!
# Coefficient maps of augmentation-kernel convolution

A genuine algebra map compatible with two augmentations induces the native map
between their coefficient kernels. This map preserves the induced convolution and
transports the actual degree-two curvature, with the original coproduct and tensor
signs. The kernel receives no unit or `MonObj` instance, and the induced map is used
without assuming that it is an isomorphism or a unital algebra map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex.Cochain

namespace CochainComplex

universe uR

variable {R : Type uR} [CommRing R]
variable {C A₁ A₂ : CochainComplex (ModuleCat R) ℤ}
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
variable [ComonObj C] [MonObj A₁] [MonObj A₂]

variable (ε₁ : A₁ ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε₁]
variable (ε₂ : A₂ ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) [IsMonHom ε₂]
variable (α : A₁ ⟶ A₂) [IsMonHom α]
variable (h : ε₁ ≫ 𝟙 _ = α ≫ ε₂)

/-- A genuine augmentation-compatible algebra map transports convolution in the actual
coefficient kernels, in all integer degrees. -/
theorem augmentationKernelConv_map {m n : ℤ}
    (f : HomComplex.Cochain C (kernel ε₁) m)
    (g : HomComplex.Cochain C (kernel ε₁) n) :
    let k : kernel ε₁ ⟶ kernel ε₂ := kernel.map ε₁ ε₂ α (𝟙 _) h
    (augmentationKernelConv ε₁ f g).comp (HomComplex.Cochain.ofHom k) (add_zero (m + n)) =
      augmentationKernelConv ε₂
        (f.comp (HomComplex.Cochain.ofHom k) (add_zero m))
        (g.comp (HomComplex.Cochain.ofHom k) (add_zero n)) := by
  intro k
  letI := moduleCochainMonoidalPreadditive (R := R)
  have hmul : augmentationKernelMul ε₁ ≫ k =
      HomologicalComplex.tensorHom k k ≫ augmentationKernelMul ε₂ := by
    change augmentationKernelMul ε₁ ≫ k = (k ⊗ₘ k) ≫ augmentationKernelMul ε₂
    exact CategoryTheory.MonoidalCategory.kernelMul_map ε₁ ε₂
      (IsMonHom.mul_hom ε₁) (IsMonHom.mul_hom ε₂) α (𝟙 _) h (IsMonHom.mul_hom α)
  have hmul_ofHom :
      (HomComplex.Cochain.ofHom (augmentationKernelMul ε₁)).comp
          (HomComplex.Cochain.ofHom k) (zero_add 0) =
        (HomComplex.Cochain.ofHom (HomologicalComplex.tensorHom k k)).comp
          (HomComplex.Cochain.ofHom (augmentationKernelMul ε₂)) (zero_add 0) := by
    have hOf := congrArg HomComplex.Cochain.ofHom hmul
    rw [HomComplex.Cochain.ofHom_comp, HomComplex.Cochain.ofHom_comp] at hOf
    exact hOf
  unfold augmentationKernelConv
  simp only [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
  rw [hmul_ofHom, ← HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    HomComplex.Cochain.tensor_comp_ofHom_tensorHom]

/-- The original degree-two curvature is transported through the native kernel map;
no Maurer–Cartan equation is assumed for either side. -/
theorem augmentationKernelCurvature_map (τ : HomComplex.Cochain C (kernel ε₁) 1) :
    let k : kernel ε₁ ⟶ kernel ε₂ := kernel.map ε₁ ε₂ α (𝟙 _) h
    let τ' : HomComplex.Cochain C (kernel ε₂) 1 :=
      τ.comp (HomComplex.Cochain.ofHom k) (add_zero 1)
    HomComplex.δ 1 (1 + 1) τ' + augmentationKernelConv ε₂ τ' τ' =
      (HomComplex.δ 1 (1 + 1) τ + augmentationKernelConv ε₁ τ τ).comp
        (HomComplex.Cochain.ofHom k) (add_zero (1 + 1)) := by
  have hMap := augmentationKernelConv_map ε₁ ε₂ α h τ τ
  dsimp only at hMap ⊢
  rw [HomComplex.δ_comp_ofHom, ← hMap, HomComplex.Cochain.add_comp]

end CochainComplex
