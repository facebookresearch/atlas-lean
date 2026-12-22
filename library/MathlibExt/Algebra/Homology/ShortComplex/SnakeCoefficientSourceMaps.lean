/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientConnecting

/-!
# Source maps of coefficient snake diagrams

A morphism of snake diagrams induces a morphism between their coefficient
images. The two middle row maps are the mapped row morphisms; the outer
row maps are induced by their commutative square using the kernel and
cokernel universal properties. These induced maps preserve identities
and composition and intertwine the raw coefficient comparisons.

The row splittings are chosen only to construct the coefficient images.
No compatibility between the splitting choices and the source morphism
is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {S T U : SnakeInput C}

/-- A source morphism induces the kernel/middle/cokernel maps of its coefficient-image square.

\(F_*(\varphi):\operatorname{Snake}(F(S))\to\operatorname{Snake}(F(T))\).

Source: derived here. -/
def coefficientImageHom (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (s' : T.L₁.Splitting) (t' : T.L₂.Splitting) (φ : S ⟶ T) :
    S.coefficientImage F s t ⟶ T.coefficientImage F s' t' where
  f₀ := kernel.map (F.mapShortComplex.map S.v₁₂) (F.mapShortComplex.map T.v₁₂)
    (F.mapShortComplex.map φ.f₁) (F.mapShortComplex.map φ.f₂)
    (by simpa only [Functor.map_comp] using congrArg F.mapShortComplex.map φ.comm₁₂.symm)
  f₁ := F.mapShortComplex.map φ.f₁
  f₂ := F.mapShortComplex.map φ.f₂
  f₃ := cokernel.map (F.mapShortComplex.map S.v₁₂) (F.mapShortComplex.map T.v₁₂)
    (F.mapShortComplex.map φ.f₁) (F.mapShortComplex.map φ.f₂)
    (by simpa only [Functor.map_comp] using congrArg F.mapShortComplex.map φ.comm₁₂.symm)
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ _
    exact kernel.lift_ι _ _ _
  comm₁₂ := by
    simpa only [Functor.map_comp] using congrArg F.mapShortComplex.map φ.comm₁₂
  comm₂₃ := by
    change F.mapShortComplex.map φ.f₂ ≫ cokernel.π _ =
      cokernel.π _ ≫ cokernel.map _ _ _ _ _
    exact (cokernel.π_desc _ _ _).symm

/-- The coefficient-image map of the identity source morphism is the identity.

\(F_*(1_S)=1_{\operatorname{Snake}(F(S))}\).

Source: derived here. -/
theorem coefficientImageHom_id (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    coefficientImageHom F s t s t (𝟙 S) = 𝟙 (S.coefficientImage F s t) := by
  apply Hom.ext
  · apply (cancel_mono (kernel.ι (F.mapShortComplex.map S.v₁₂))).1
    simp only [coefficientImageHom, id_f₀, id_f₁, Functor.map_id,
      kernel.map, kernel.lift_ι, Category.id_comp, Category.comp_id]
  · simp only [coefficientImageHom, id_f₁, Functor.map_id]
  · simp only [coefficientImageHom, id_f₂, Functor.map_id]
  · apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
    simp only [coefficientImageHom, id_f₃, id_f₂, Functor.map_id,
      cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

/-- Coefficient-image source maps preserve composition.

\(F_*(\varphi\star\psi)=F_*(\varphi)\star F_*(\psi)\).

Source: derived here. -/
theorem coefficientImageHom_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (s' : T.L₁.Splitting) (t' : T.L₂.Splitting)
    (s'' : U.L₁.Splitting) (t'' : U.L₂.Splitting) (φ : S ⟶ T) (ψ : T ⟶ U) :
    coefficientImageHom F s t s'' t'' (φ ≫ ψ) =
      coefficientImageHom F s t s' t' φ ≫ coefficientImageHom F s' t' s'' t'' ψ := by
  apply Hom.ext
  · apply (cancel_mono (kernel.ι (F.mapShortComplex.map U.v₁₂))).1
    simp only [coefficientImageHom, comp_f₀, comp_f₁, Functor.map_comp,
      Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  · simp only [coefficientImageHom, comp_f₁, Functor.map_comp]
  · simp only [coefficientImageHom, comp_f₂, Functor.map_comp]
  · apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
    simp only [coefficientImageHom, comp_f₃, comp_f₂, Functor.map_comp,
      Category.assoc, cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]

/-- The raw kernel comparison is natural with respect to a source morphism.

\(F(\varphi_0)\star\kappa_T=\kappa_S\star F_*(\varphi)_0\).

Source: derived here. -/
theorem coefficientKernelComparison_source (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (s' : T.L₁.Splitting) (t' : T.L₂.Splitting) (φ : S ⟶ T) :
    F.mapShortComplex.map φ.f₀ ≫ T.coefficientKernelComparison F =
      S.coefficientKernelComparison F ≫ (coefficientImageHom F s t s' t' φ).f₀ := by
  apply (cancel_mono (kernel.ι (F.mapShortComplex.map T.v₁₂))).1
  simp only [coefficientImageHom, coefficientKernelComparison, Category.assoc,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
  simpa only [Functor.map_comp] using congrArg F.mapShortComplex.map φ.comm₀₁

/-- The raw cokernel comparison is natural with respect to a source morphism.

\(F_*(\varphi)_3\star\zeta_T=\zeta_S\star F(\varphi_3)\).

Source: derived here. -/
theorem coefficientCokernelComparison_source (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (s' : T.L₁.Splitting) (t' : T.L₂.Splitting) (φ : S ⟶ T) :
    (coefficientImageHom F s t s' t' φ).f₃ ≫ T.coefficientCokernelComparison F =
      S.coefficientCokernelComparison F ≫ F.mapShortComplex.map φ.f₃ := by
  apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
  simp only [coefficientImageHom, coefficientCokernelComparison, Category.assoc,
    cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
  simpa only [Functor.map_comp] using congrArg F.mapShortComplex.map φ.comm₂₃

end CategoryTheory.ShortComplex.SnakeInput
