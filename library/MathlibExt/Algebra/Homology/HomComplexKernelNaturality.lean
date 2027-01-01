/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelLift

/-!
# Coefficient transport of homogeneous kernel lifts

A commuting square of coefficient complex maps induces the native map of kernels.
Postcomposition of an arbitrary integer-degree cochain by this map has the original
inclusion characteristic. A cochain annihilated by the first coefficient map remains
annihilated after transport, and its actual kernel lift is transported to the actual
second lift. The same lift commutes with the Hom differential in every pair of degrees.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe u v

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteLimits E]
variable {P A₁ A₂ B₁ B₂ : CochainComplex E ℤ} {n : ℤ}

/-- The native coefficient-kernel map retains the original post-inclusion cochain. -/
theorem comp_kernel_map_ι (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain P (kernel ε₁) n) :
    (f.comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n)).comp
        (ofHom (kernel.ι ε₂)) (add_zero n) =
      (f.comp (ofHom (kernel.ι ε₁)) (add_zero n)).comp (ofHom α) (add_zero n) := by
  rw [comp_assoc_of_second_is_zero_cochain, ← ofHom_comp, kernel.lift_ι,
    ofHom_comp, ← comp_assoc_of_second_is_zero_cochain]

/-- An actual coefficient square transports the original annihilated cochain and its kernel
lift. The annihilation of the transported cochain is derived from that square. -/
theorem liftKernel_naturality (ε₁ : A₁ ⟶ B₁) (ε₂ : A₂ ⟶ B₂)
    (α : A₁ ⟶ A₂) (β : B₁ ⟶ B₂) (h : ε₁ ≫ β = α ≫ ε₂)
    (f : Cochain P A₁ n) (hf : f.comp (ofHom ε₁) (add_zero n) = 0) :
    (liftKernel ε₁ f hf).comp (ofHom (kernel.map ε₁ ε₂ α β h)) (add_zero n) =
      liftKernel ε₂ (f.comp (ofHom α) (add_zero n)) (by
        rw [comp_assoc_of_second_is_zero_cochain, ← ofHom_comp, ← h, ofHom_comp,
          ← comp_assoc_of_second_is_zero_cochain, hf,
          CochainComplex.HomComplex.Cochain.zero_comp]) := by
  apply comp_ofHom_kernel_injective ε₂
  dsimp only
  rw [comp_kernel_map_ι, liftKernel_comp_ι, liftKernel_comp_ι]

/-- The original homogeneous lift commutes with the Hom differential, with no cocycle
hypothesis and no restriction on the two integer indices. -/
theorem liftKernel_δ (ε : A₁ ⟶ B₁) (f : Cochain P A₁ n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) (m : ℤ) :
    HomComplex.δ n m (liftKernel ε f hf) =
      liftKernel ε (HomComplex.δ n m f) (by
        rw [← HomComplex.δ_comp_ofHom, hf, HomComplex.δ_zero]) := by
  apply comp_ofHom_kernel_injective ε
  dsimp only
  rw [← HomComplex.δ_comp_ofHom, liftKernel_comp_ι, liftKernel_comp_ι]

variable {Q : CochainComplex E ℤ}

/-- The actual homogeneous kernel lift commutes with source precomposition;
the transformed annihilation follows from the original condition. -/
theorem liftKernel_precomp (ε : A₁ ⟶ B₁) (u : Q ⟶ P) (f : Cochain P A₁ n)
    (hf : f.comp (ofHom ε) (add_zero n) = 0) :
    (ofHom u).comp (liftKernel ε f hf) (zero_add n) =
      liftKernel ε ((ofHom u).comp f (zero_add n)) (by
        rw [comp_assoc_of_first_is_zero_cochain, hf, Cochain.comp_zero]) := by
  apply comp_ofHom_kernel_injective ε
  dsimp only
  rw [comp_assoc_of_first_is_zero_cochain, liftKernel_comp_ι, liftKernel_comp_ι]

end CochainComplex.HomComplex.Cochain
