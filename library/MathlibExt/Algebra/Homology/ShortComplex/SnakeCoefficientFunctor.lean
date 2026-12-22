/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientSourceMaps

/-!
# Coefficient images of diagrams of split snake inputs

Pointwise splittings of the two middle rows allow an additive functor to
act on a diagram of snake inputs. Its source maps are the induced
kernel/middle/cokernel maps. The raw kernel and cokernel comparisons are
natural transformations of the corresponding short-complex diagrams.

The splitting choices need not form natural transformations. The native
snake sequence functor can be composed with this coefficient-image
functor to obtain the entire six-term diagram and its connecting maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uA vA uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : A ⥤ SnakeInput C) (F : C ⥤ D) [F.Additive]
  (s : ∀ X, (P.obj X).L₁.Splitting) (t : ∀ X, (P.obj X).L₂.Splitting)

/-- The pointwise coefficient images and their induced source maps form a functor.

\(\operatorname{Snake}_F(P):A\to\operatorname{SnakeInput}(D)\).

Source: derived here. -/
def coefficientImageFunctor : A ⥤ SnakeInput D where
  obj X := (P.obj X).coefficientImage F (s X) (t X)
  map {X Y} f := coefficientImageHom F (s X) (t X) (s Y) (t Y) (P.map f)
  map_id X := by
    rw [P.map_id]
    exact coefficientImageHom_id F (s X) (t X)
  map_comp {X Y Z} f g := by
    rw [P.map_comp]
    exact coefficientImageHom_comp F (s X) (t X) (s Y) (t Y) (s Z) (t Z)
      (P.map f) (P.map g)

/-- The raw kernel comparisons are natural in the diagram index.

\(\kappa_F:F(P_0)\Longrightarrow\operatorname{Snake}_F(P)_0\).

Source: derived here. -/
def coefficientKernelComparisonNatTrans :
    P ⋙ functorL₀ (C := C) ⋙ F.mapShortComplex ⟶
      coefficientImageFunctor P F s t ⋙ functorL₀ (C := D) where
  app X := (P.obj X).coefficientKernelComparison F
  naturality {X Y} f := by
    change F.mapShortComplex.map (P.map f).f₀ ≫
        (P.obj Y).coefficientKernelComparison F =
      (P.obj X).coefficientKernelComparison F ≫
        (coefficientImageHom F (s X) (t X) (s Y) (t Y) (P.map f)).f₀
    exact coefficientKernelComparison_source F (s X) (t X) (s Y) (t Y) (P.map f)

/-- The raw cokernel comparisons are natural in the diagram index.

\(\zeta_F:\operatorname{Snake}_F(P)_3\Longrightarrow F(P_3)\).

Source: derived here. -/
def coefficientCokernelComparisonNatTrans :
    coefficientImageFunctor P F s t ⋙ functorL₃ (C := D) ⟶
      P ⋙ functorL₃ (C := C) ⋙ F.mapShortComplex where
  app X := (P.obj X).coefficientCokernelComparison F
  naturality {X Y} f := by
    change (coefficientImageHom F (s X) (t X) (s Y) (t Y) (P.map f)).f₃ ≫
        (P.obj Y).coefficientCokernelComparison F =
      (P.obj X).coefficientCokernelComparison F ≫ F.mapShortComplex.map (P.map f).f₃
    exact coefficientCokernelComparison_source F (s X) (t X) (s Y) (t Y) (P.map f)

end CategoryTheory.ShortComplex.SnakeInput
