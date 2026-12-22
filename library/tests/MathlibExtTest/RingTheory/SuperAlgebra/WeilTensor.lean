/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilTensor

/-! Generic native grading consumers and a scalar tensor over the integers,
where two is not invertible. Nontrivial characteristic-two exterior tensors
are exercised in `ExteriorAlgebra/ParityTests`. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.SuperWeilTensor

section Generic

variable {R : Type*} [CommRing R]
variable {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

example (U : Submodule R A) (V : Submodule R B) (a : U) (b : V) :
    ((a : A) ᵍ⊗ₜ[R] (b : B) : 𝒜 ᵍ⊗[R] ℬ) ∈
      GradedTensorProduct.tensorSubmodule 𝒜 ℬ U V :=
  GradedTensorProduct.tmul_mem_tensorSubmodule 𝒜 ℬ U V a.property b.property

example (U U' : Submodule R A) (V V' : Submodule R B)
    (hU : Set.MapsTo (GradedAlgebra.gradeInvolution 𝒜) U' U') (hV : V.IsHomogeneous ℬ) :
    GradedTensorProduct.tensorSubmodule 𝒜 ℬ U V *
      GradedTensorProduct.tensorSubmodule 𝒜 ℬ U' V' ≤
        GradedTensorProduct.tensorSubmodule 𝒜 ℬ (U * U') (V * V') :=
  GradedTensorProduct.tensorSubmodule_mul_le 𝒜 ℬ U U' V V' hU hV

example (a c : A) (b d : B) :
    (a ᵍ⊗ₜ[R] b * c ᵍ⊗ₜ[R] d : 𝒜 ᵍ⊗[R] ℬ) =
      (a * c) ᵍ⊗ₜ[R] (GradedAlgebra.proj ℬ 0 b * d) +
        (a * GradedAlgebra.gradeInvolution 𝒜 c) ᵍ⊗ₜ[R] (GradedAlgebra.proj ℬ 1 b * d) :=
  GradedTensorProduct.tmul_mul_parity 𝒜 ℬ a c b d

example (h𝒜 : GradedAlgebra.IsSupercommutative 𝒜)
    (hℬ : GradedAlgebra.IsSupercommutative ℬ) : SuperCommAlgebra R (𝒜 ᵍ⊗[R] ℬ) :=
  GradedTensorProduct.superCommAlgebra 𝒜 ℬ h𝒜 hℬ

example (f : 𝒜 →ₐᵍ[R] GradedAlgebra.trivialGrading R R)
    (g : ℬ →ₐᵍ[R] GradedAlgebra.trivialGrading R R) (a : A) (b : B) :
    GradedTensorProduct.tensorAugmentation 𝒜 ℬ f g (a ᵍ⊗ₜ[R] b) = f a * g b :=
  GradedTensorProduct.tensorAugmentation_tmul 𝒜 ℬ f g a b

example (ε : A →ₐ[R] R) (hodd : ∀ x ∈ 𝒜 1, ε x = 0) :
    (AlgHom.toTriviallyGradedHom 𝒜 ε hodd).toAlgHom = ε :=
  AlgHom.toTriviallyGradedHom_toAlgHom 𝒜 ε hodd

example (f : 𝒜 →ₐᵍ[R] ℬ) (x : A) :
    f (GradedAlgebra.gradeInvolution 𝒜 x) = GradedAlgebra.gradeInvolution ℬ (f x) :=
  f.map_gradeInvolution x

example : (GradedAlgebra.gradeInvolutionHom 𝒜).toAlgHom =
    GradedAlgebra.gradeInvolution 𝒜 := GradedAlgebra.gradeInvolutionHom_toAlgHom 𝒜

end Generic

section EigenspaceSpecialization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (p : A →ₐ[R] A) [GradedAlgebra p.parityPiece]

example (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) {x : A}
    (hx : x ∈ δ.augmentationIdealFiltration n) : p x ∈ δ.augmentationIdealFiltration n :=
  AlgHom.augmentationIdealFiltration_parity_mem p δ hδ n hx

example (δ : A →ₐ[R] R) (hδ : ∀ x, δ (p x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous p.parityPiece :=
  δ.augmentationIdealFiltration_isHomogeneous p.parityPiece
    (fun _ hx ↦ δ.apply_eq_zero_of_mem_parityPiece_one p hδ hx) n

example (a b : A) :
    GradedTensorProduct.parity p.parityPiece p.parityPiece (a ᵍ⊗ₜ[R] b) =
      p a ᵍ⊗ₜ[R] p b := GradedTensorProduct.parity_tmul_of_eigenspace p p a b

end EigenspaceSpecialization

section Integers

local notation "G" => GradedAlgebra.trivialGrading ℤ ℤ

example : ¬ IsUnit (2 : ℤ) := by decide

example : GradedTensorProduct.tensorAugmentation G G
    (GradedAlgHom.id ℤ G) (GradedAlgHom.id ℤ G) ((3 : ℤ) ᵍ⊗ₜ[ℤ] (4 : ℤ)) = 12 := rfl

example (x : ℤ) : GradedAlgebra.gradeInvolution G x = x := by
  have hx : x ∈ G 0 := by simp [GradedAlgebra.trivialGrading]
  simpa only [uzpow_zero, one_smul] using GradedAlgebra.gradeInvolution_of_mem G hx

end Integers

end MathlibExtTest.SuperWeilTensor
