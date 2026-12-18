/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalArrowDoubleFunctor
public import MathlibExt.Algebra.Homology.DoubleOriginalArrowAdditiveFunctor
public import MathlibExt.Algebra.Homology.DoubleOriginalArrowFunctorTransformation

/-!
# Actual original-arrow double/functor natural Iso and transformation coherence

The native double/functor Isos are natural on the original Arrow
category, using actual original squares. Arbitrary transformations of
additive coefficient functors retain this natural Iso square; their
native Arrow maps keep the original source/target components.
No expected natural comparison Iso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]

/-- **Actual additive-functor/native-double natural Iso on original arrows.**
Local data: $C,D$ are preadditive with zero objects and independent universes.
The functor $F:C\to D$ is additive, $\theta:F\to G$ is arbitrary when named, and
$e_{F,a}:F_*\mathcal D(a)\cong\mathcal D(F(a))$ is the constructed native double/functor Iso.

Fix preadditive $C,D$ with zero objects and independent universes and additive $F:C\to D$.
The actual native double/functor Isos form
$\mathcal D_C;F_*\cong F_{\mathrm{Arrow}};\mathcal D_D$,
natural in every native original arrow square. The components are the constructed native
double/functor Isos, not an assumed model equivalence.

Source: derived here.
-/
def originalArrowDoubleAdditiveNatIso (F : C ⥤ D) [F.Additive] :
    originalArrowDoubleFunctor C ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      F.mapArrow ⋙ originalArrowDoubleFunctor D :=
  NatIso.ofComponents (fun a => doubleAdditiveFunctorIso F a.hom) (by
    intro a b σ
    change (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm) ≫
      (doubleAdditiveFunctorIso F b.hom).hom =
      (doubleAdditiveFunctorIso F a.hom).hom ≫
        doubleOriginalArrowMap (F.map σ.left) (F.map σ.right)
          (by simpa only [← F.map_comp] using F.congr_map (Arrow.w σ).symm)
    exact doubleOriginalArrowMap_functor_exchange F σ.left σ.right (Arrow.w σ).symm)

/-- **The actual original-arrow additive natural Iso has its native component.**
Local data: $C,D$ are preadditive with zero objects and independent universes.
The functor $F:C\to D$ is additive, $\theta:F\to G$ is arbitrary when named, and
$e_{F,a}:F_*\mathcal D(a)\cong\mathcal D(F(a))$ is the constructed native double/functor Iso.

Fix $C,D,F$ as above and native original arrow $a$.
The actual component is $e_{F,a.hom}:F_*\operatorname{double}(a.hom)
\cong\operatorname{double}(F(a.hom))$.

Source: derived here.
-/
theorem originalArrowDoubleAdditiveNatIso_app (F : C ⥤ D) [F.Additive] (a : Arrow C) :
    (originalArrowDoubleAdditiveNatIso F).app a = doubleAdditiveFunctorIso F a.hom := rfl

/-- **Arbitrary coefficient-functor transformations retain the actual original-arrow double Iso.**
Local data: $C,D$ are preadditive with zero objects and independent universes.
The functor $F:C\to D$ is additive, $\theta:F\to G$ is arbitrary when named, and
$e_{F,a}:F_*\mathcal D(a)\cong\mathcal D(F(a))$ is the constructed native double/functor Iso.

Fix $C,D$ as above, additive $F,G:C\to D$ and arbitrary $\theta:F\to G$.
Let $\theta_*$ be its actual native complex transformation and
$\theta_{\mathrm{Arrow}}$ its native original-arrow transformation.
Then $\mathcal D_C\theta_*;e_G=e_F;\theta_{\mathrm{Arrow}}\mathcal D_D$ as actual
natural transformations, with no invertibility of $\theta$ assumed.

Source: derived here.
-/
theorem originalArrowDoubleAdditiveNatIso_transformation {F G : C ⥤ D}
    [F.Additive] [G.Additive] (θ : F ⟶ G) :
    Functor.whiskerLeft (originalArrowDoubleFunctor C)
        (θ.mapHomologicalComplex (ComplexShape.up ℤ)) ≫
      (originalArrowDoubleAdditiveNatIso G).hom =
    (originalArrowDoubleAdditiveNatIso F).hom ≫
      Functor.whiskerRight ((Functor.mapArrowFunctor C D).map θ)
        (originalArrowDoubleFunctor D) := by
  apply NatTrans.ext
  intro a
  change (θ.mapHomologicalComplex (ComplexShape.up ℤ)).app
        (double a.hom (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≫
      (doubleAdditiveFunctorIso G a.hom).hom =
    (doubleAdditiveFunctorIso F a.hom).hom ≫
      doubleOriginalArrowMap (θ.app a.left) (θ.app a.right) (θ.naturality a.hom)
  exact doubleOriginalFunctorTransformation_exchange a.hom θ

end HomologicalComplex
