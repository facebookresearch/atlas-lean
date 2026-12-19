/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientTransformations

/-!
# Mixed source and coefficient naturality of snake diagrams

A source morphism and a natural transformation of coefficient functors
give a commutative square of coefficient snake diagrams. The outer
components are determined by their kernel/cokernel characteristics; the
middle components are the naturality equations of the transformation.
Consequently the coefficient-image functor of a split snake diagram is
natural with respect to arbitrary coefficient transformations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uA vA uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] {S T : SnakeInput C}

/-- Source transport commutes with a coefficient transformation on the entire snake diagram.

\(F_*(\varphi)\star\theta_T=\theta_S\star G_*(\varphi)\).

Source: derived here. -/
theorem coefficientImageMap_source (s : S.L₁.Splitting) (t : S.L₂.Splitting)
    (s' : T.L₁.Splitting) (t' : T.L₂.Splitting) (φ : S ⟶ T) (τ : F ⟶ G) :
    coefficientImageHom F s t s' t' φ ≫ T.coefficientImageMap F G s' t' τ =
      S.coefficientImageMap F G s t τ ≫ coefficientImageHom G s t s' t' φ := by
  have h₁ : F.mapShortComplex.map φ.f₁ ≫ T.L₁.mapNatTrans τ =
      S.L₁.mapNatTrans τ ≫ G.mapShortComplex.map φ.f₁ := by
    apply ShortComplex.hom_ext
    · exact τ.naturality φ.f₁.τ₁
    · exact τ.naturality φ.f₁.τ₂
    · exact τ.naturality φ.f₁.τ₃
  have h₂ : F.mapShortComplex.map φ.f₂ ≫ T.L₂.mapNatTrans τ =
      S.L₂.mapNatTrans τ ≫ G.mapShortComplex.map φ.f₂ := by
    apply ShortComplex.hom_ext
    · exact τ.naturality φ.f₂.τ₁
    · exact τ.naturality φ.f₂.τ₂
    · exact τ.naturality φ.f₂.τ₃
  apply Hom.ext
  · apply (cancel_mono (kernel.ι (G.mapShortComplex.map T.v₁₂))).1
    simp only [comp_f₀, coefficientImageHom, coefficientImageMap, Category.assoc,
      kernel.map, kernel.lift_ι, kernel.lift_ι_assoc]
    simpa only [Category.assoc] using
      congrArg (fun q => kernel.ι (F.mapShortComplex.map S.v₁₂) ≫ q) h₁
  · exact h₁
  · exact h₂
  · apply (cancel_epi (cokernel.π (F.mapShortComplex.map S.v₁₂))).1
    simp only [comp_f₃, coefficientImageHom, coefficientImageMap, Category.assoc,
      cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc]
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ cokernel.π (G.mapShortComplex.map T.v₁₂)) h₂

variable {A : Type uA} [Category.{vA} A]
  (P : A ⥤ SnakeInput C) (s : ∀ X, (P.obj X).L₁.Splitting)
  (t : ∀ X, (P.obj X).L₂.Splitting)

/-- A coefficient transformation induces a natural transformation of coefficient-image diagrams.

\(\theta:\operatorname{Snake}_F(P)\Longrightarrow\operatorname{Snake}_G(P)\).

Source: derived here. -/
def coefficientImageNatTrans (τ : F ⟶ G) :
    coefficientImageFunctor P F s t ⟶ coefficientImageFunctor P G s t where
  app X := (P.obj X).coefficientImageMap F G (s X) (t X) τ
  naturality {X Y} f := by
    exact coefficientImageMap_source F G (s X) (t X) (s Y) (t Y) (P.map f) τ

end CategoryTheory.ShortComplex.SnakeInput
