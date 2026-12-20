/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeCoefficientActions

/-!
# Joint source and coefficient naturality of row defects

An ordinary commuting row square that intertwines the two original coefficient
operators also intertwines the induced kernel-row and cokernel-row actions.
Combining those native characteristics with the connecting square gives a joint
coefficient and source naturality law on the actual defect sequence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uB

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {B : Type uB} [Ring B] {S₀ S₁ T₀ T₁ : ShortComplex C}
variable (φ : S₀ ⟶ S₁) (ψ : T₀ ⟶ T₁)
variable (u : S₀ ⟶ T₀) (v : S₁ ⟶ T₁) (w : φ ≫ v = u ≫ ψ)
variable (θS₀ : B →+* End S₀) (θS₁ : B →+* End S₁)
variable (θT₀ : B →+* End T₀) (θT₁ : B →+* End T₁)
variable (hφ : ∀ b, (θS₀ b).asHom ≫ φ = φ ≫ (θS₁ b).asHom)
variable (hψ : ∀ b, (θT₀ b).asHom ≫ ψ = ψ ≫ (θT₁ b).asHom)
variable (hu : ∀ b, (θS₀ b).asHom ≫ u = u ≫ (θT₀ b).asHom)
variable (hv : ∀ b, (θS₁ b).asHom ≫ v = v ≫ (θT₁ b).asHom)

include hu in
/-- The kernel map of a source square intertwines its primitive coefficient operators. -/
@[reassoc] theorem morphismSnakeKernelCoefficient_naturality (b : B) :
    morphismSnakeKernelCoefficientMap φ θS₀ θS₁ hφ b ≫ kernel.map φ ψ u v w =
      kernel.map φ ψ u v w ≫ morphismSnakeKernelCoefficientMap ψ θT₀ θT₁ hψ b := by
  apply (cancel_mono (kernel.ι ψ)).1
  simpa only [Category.assoc, morphismSnakeKernelCoefficientMap, kernel.map,
    kernel.lift_ι, kernel.lift_ι_assoc] using
      congrArg (fun a => kernel.ι φ ≫ a) (hu b)

include hv in
/-- The cokernel map of a source square intertwines its primitive coefficient operators. -/
@[reassoc] theorem morphismSnakeCokernelCoefficient_naturality (b : B) :
    morphismSnakeCokernelCoefficientMap φ θS₀ θS₁ hφ b ≫ cokernel.map φ ψ u v w =
      cokernel.map φ ψ u v w ≫ morphismSnakeCokernelCoefficientMap ψ θT₀ θT₁ hψ b := by
  apply (cancel_epi (cokernel.π φ)).1
  simpa only [Category.assoc, morphismSnakeCokernelCoefficientMap, cokernel.map,
    cokernel.π_desc, cokernel.π_desc_assoc] using
      congrArg (fun a => a ≫ cokernel.π ψ) (hv b)

include hu in
/-- The bundled coefficient action on the kernel row has the same original source naturality. -/
@[reassoc] theorem morphismSnakeKernelCoefficientAction_naturality (b : B) :
    (morphismSnakeKernelCoefficientAction φ θS₀ θS₁ hφ b).asHom ≫
        kernel.map φ ψ u v w =
      kernel.map φ ψ u v w ≫
        (morphismSnakeKernelCoefficientAction ψ θT₀ θT₁ hψ b).asHom :=
  morphismSnakeKernelCoefficient_naturality φ ψ u v w θS₀ θS₁ θT₀ θT₁ hφ hψ hu b

include hv in
/-- The bundled coefficient action on the cokernel row has the same original source naturality. -/
@[reassoc] theorem morphismSnakeCokernelCoefficientAction_naturality (b : B) :
    (morphismSnakeCokernelCoefficientAction φ θS₀ θS₁ hφ b).asHom ≫
        cokernel.map φ ψ u v w =
      cokernel.map φ ψ u v w ≫
        (morphismSnakeCokernelCoefficientAction ψ θT₀ θT₁ hψ b).asHom :=
  morphismSnakeCokernelCoefficient_naturality φ ψ u v w θS₀ θS₁ θT₀ θT₁ hφ hψ hv b

variable (hS₀ : S₀.Exact) (hS₁ : S₁.Exact) (hT₀ : T₀.Exact) (hT₁ : T₁.Exact)
variable [Epi S₀.g] [Mono S₁.f] [Epi T₀.g] [Mono T₁.f]

include hv in
/-- The actual connecting map respects a source square followed by a coefficient action. -/
@[reassoc] theorem morphismSnakeδ_source_coefficient_naturality (b : B) :
    morphismSnakeδ φ hS₀ hS₁ ≫
        (morphismSnakeCokernelCoefficientMap φ θS₀ θS₁ hφ b ≫
          cokernel.map φ ψ u v w).τ₁ =
      (kernel.map φ ψ u v w ≫
        morphismSnakeKernelCoefficientMap ψ θT₀ θT₁ hψ b).τ₃ ≫
          morphismSnakeδ ψ hT₀ hT₁ := by
  calc
    _ = morphismSnakeδ φ hS₀ hS₁ ≫
        (cokernel.map φ ψ u v w ≫
          morphismSnakeCokernelCoefficientMap ψ θT₀ θT₁ hψ b).τ₁ := by
      rw [morphismSnakeCokernelCoefficient_naturality
        φ ψ u v w θS₀ θS₁ θT₀ θT₁ hφ hψ hv b]
    _ = (kernel.map φ ψ u v w).τ₃ ≫ morphismSnakeδ ψ hT₀ hT₁ ≫
        (morphismSnakeCokernelCoefficientMap ψ θT₀ θT₁ hψ b).τ₁ := by
      simp only [ShortComplex.comp_τ₁, Category.assoc]
      rw [← Category.assoc,
        morphismSnakeδ_naturality φ ψ hS₀ hS₁ hT₀ hT₁ u v w]
    _ = _ := by
      simp only [ShortComplex.comp_τ₃, Category.assoc]
      rw [morphismSnakeδ_coefficient ψ θT₀ θT₁ hψ hT₀ hT₁ b]

end CategoryTheory.ShortComplex
