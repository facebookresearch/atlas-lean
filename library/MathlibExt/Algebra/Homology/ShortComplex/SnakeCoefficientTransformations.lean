/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientConnecting

/-!
# Natural transformations of coefficient snake diagrams

A natural transformation between additive functors induces a morphism
between their coefficient snake diagrams. Its first and second rows are
the componentwise natural transformation; its outer rows are the induced
kernel and cokernel maps. These maps compose and intertwine the kernel
and cokernel comparison maps. The connecting square is then the native
naturality equation for morphisms of snake diagrams.

The natural transformation need not be invertible, monic or epic. Neither
functor is required to preserve kernels, cokernels or exact sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : SnakeInput C) (F G H : C ⥤ D) [F.Additive] [G.Additive] [H.Additive]

private theorem mapShortComplex_naturality (τ : F ⟶ G)
    {L M : ShortComplex C} (φ : L ⟶ M) :
    F.mapShortComplex.map φ ≫ M.mapNatTrans τ =
      L.mapNatTrans τ ≫ G.mapShortComplex.map φ := by
  apply ShortComplex.hom_ext
  · exact τ.naturality φ.τ₁
  · exact τ.naturality φ.τ₂
  · exact τ.naturality φ.τ₃

/-- A coefficient transformation induces a morphism of the coefficient snake diagrams.

\(\theta_\tau:\operatorname{Snake}(F(S))\to\operatorname{Snake}(G(S))\).

Source: derived here. -/
def coefficientImageMap (s : S.L₁.Splitting) (t : S.L₂.Splitting) (τ : F ⟶ G) :
    S.coefficientImage F s t ⟶ S.coefficientImage G s t where
  f₀ := kernel.map (F.mapShortComplex.map S.v₁₂) (G.mapShortComplex.map S.v₁₂)
    (S.L₁.mapNatTrans τ) (S.L₂.mapNatTrans τ)
    (by exact mapShortComplex_naturality F G τ S.v₁₂)
  f₁ := S.L₁.mapNatTrans τ
  f₂ := S.L₂.mapNatTrans τ
  f₃ := cokernel.map (F.mapShortComplex.map S.v₁₂) (G.mapShortComplex.map S.v₁₂)
    (S.L₁.mapNatTrans τ) (S.L₂.mapNatTrans τ)
    (by exact mapShortComplex_naturality F G τ S.v₁₂)
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ _
    exact kernel.lift_ι _ _ _
  comm₁₂ := by exact (mapShortComplex_naturality F G τ S.v₁₂).symm
  comm₂₃ := by
    change S.L₂.mapNatTrans τ ≫ cokernel.π _ = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    exact (cokernel.π_desc _ _ _).symm

/-- The identity coefficient transformation induces the identity snake-diagram morphism.

\(\theta_{1_F}=1_{\operatorname{Snake}(F(S))}\).

Source: derived here. -/
theorem coefficientImageMap_id (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    S.coefficientImageMap F F s t (𝟙 F) = 𝟙 (S.coefficientImage F s t) := by
  apply Hom.ext
  · apply (cancel_mono (kernel.ι (F.mapShortComplex.map S.v₁₂))).1
    simp only [coefficientImageMap, id_f₀, kernel.map, kernel.lift_ι,
      Category.id_comp]
    apply ShortComplex.hom_ext <;> simp
  · apply ShortComplex.hom_ext <;> rfl
  · apply ShortComplex.hom_ext <;> rfl
  · apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
    simp only [coefficientImageMap, id_f₃, cokernel.map, cokernel.π_desc,
      Category.comp_id]
    apply ShortComplex.hom_ext <;> simp

/-- Composition of coefficient transformations gives composition of snake-diagram morphisms.

\(\theta_{\tau\star\sigma}=\theta_\tau\star\theta_\sigma\).

Source: derived here. -/
theorem coefficientImageMap_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (τ : F ⟶ G) (σ : G ⟶ H) :
    S.coefficientImageMap F H s t (τ ≫ σ) =
      S.coefficientImageMap F G s t τ ≫ S.coefficientImageMap G H s t σ := by
  apply Hom.ext
  · apply (cancel_mono (kernel.ι (H.mapShortComplex.map S.v₁₂))).1
    simp only [comp_f₀, coefficientImageMap, Category.assoc, kernel.map,
      kernel.lift_ι, kernel.lift_ι_assoc]
    apply ShortComplex.hom_ext <;> simp [Category.assoc]
  · apply ShortComplex.hom_ext <;> rfl
  · apply ShortComplex.hom_ext <;> rfl
  · apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
    simp only [comp_f₃, coefficientImageMap, Category.assoc, cokernel.map,
      cokernel.π_desc, cokernel.π_desc_assoc]
    apply ShortComplex.hom_ext <;> simp [Category.assoc]

/-- The kernel comparison intertwines a coefficient transformation and its induced kernel map.

\(\kappa_F\star\theta_0=\tau_{L_0}\star\kappa_G\).

Source: derived here. -/
theorem coefficientKernelComparison_naturality (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (τ : F ⟶ G) :
    S.coefficientKernelComparison F ≫ (S.coefficientImageMap F G s t τ).f₀ =
      S.L₀.mapNatTrans τ ≫ S.coefficientKernelComparison G := by
  apply (cancel_mono (kernel.ι (G.mapShortComplex.map S.v₁₂))).1
  simp only [coefficientImageMap, coefficientKernelComparison, Category.assoc,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  exact mapShortComplex_naturality F G τ S.v₀₁

/-- The cokernel comparison intertwines the induced cokernel map and a coefficient transformation.

\(\theta_3\star\zeta_G=\zeta_F\star\tau_{L_3}\).

Source: derived here. -/
theorem coefficientCokernelComparison_naturality (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (τ : F ⟶ G) :
    (S.coefficientImageMap F G s t τ).f₃ ≫ S.coefficientCokernelComparison G =
      S.coefficientCokernelComparison F ≫ S.L₃.mapNatTrans τ := by
  apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
  simp only [coefficientImageMap, coefficientCokernelComparison, Category.assoc,
    cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
  exact (mapShortComplex_naturality F G τ S.v₂₃).symm

end CategoryTheory.ShortComplex.SnakeInput
