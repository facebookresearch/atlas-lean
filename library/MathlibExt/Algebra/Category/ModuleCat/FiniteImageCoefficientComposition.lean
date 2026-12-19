/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageCoefficientCategory
public import MathlibExt.Algebra.Category.ModuleCat.FiniteImageFunctorCompositionPreservation
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Whiskering

/-!
# Actual composition of finite-image coefficient objects

Native uncurrying gives the ordinary composition functor on actual coefficient
functors. Structural preservation for the composite is earned from the two
original coefficients, and native full-subcategory lifting retains all maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped CategoryTheory.Prod

namespace ModuleCat

universe uT uS uR vT vS vR
variable (T : Type uT) (S : Type uS) (R : Type uR) [Ring T] [Ring S] [Ring R]

/-- **The underlying actual coefficient-composition functor is native.**
For rings $T,S,R$ and independent module worlds, use the full categories of
actual finite-image coefficients $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$
and $G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$. Native whiskering and
uncurrying retain the original composite $G\circ F$ and every pair of transformations.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
def actualFiniteImageCoefficientCompositionBase :
    ActualFiniteImageCoefficient.{uT, uS, vT, vS} (S := T) (R := S) ×
        ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R) ⥤
      (ModuleCat.{vT} T ⥤ ModuleCat.{vR} R) :=
  (actualFiniteImageCoefficientForget (S := T) (R := S)).prod
      (actualFiniteImageCoefficientForget (S := S) (R := R)) ⋙
    uncurry.obj (whiskeringLeft (ModuleCat.{vT} T) (ModuleCat.{vS} S) (ModuleCat.{vR} R))

/-- **The original composable coefficients earn the structural predicate of their composite.**
For actual $F:T\text{-modules}\to S\text{-modules}$ and $G:S\text{-modules}\to R\text{-modules}$,
each preserving every cospan limit and span colimit, their unchanged composite
also preserves those original finite diagrams. Native diagram isomorphisms and
composition of preservation supply the result, not an extra composite hypothesis.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
theorem actualFiniteImageCoefficientCompositionBase_property
    (x : ActualFiniteImageCoefficient.{uT, uS, vT, vS} (S := T) (R := S) ×
      ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R)) :
    actualFiniteImageCoefficientProperty.{uT, uR, vT, vR} (S := T) (R := R)
      ((actualFiniteImageCoefficientCompositionBase (T := T) (S := S) (R := R)).obj x) := by
  constructor
  · intro X Y Z f g
    change PreservesLimit (cospan f g) (x.1.obj ⋙ x.2.obj)
    infer_instance
  · intro X Y Z f g
    change PreservesColimit (span f g) (x.1.obj ⋙ x.2.obj)
    infer_instance

/-- **Actual composition lifts through the native full category of finite-image coefficients.**
For fixed $T,S,R$, the native composition functor on the two original coefficient
categories satisfies the structural target predicate proved above. Native
ObjectProperty.lift therefore retains the actual composite and its transformations.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
def actualFiniteImageCoefficientComposition :
    ActualFiniteImageCoefficient.{uT, uS, vT, vS} (S := T) (R := S) ×
        ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R) ⥤
      ActualFiniteImageCoefficient.{uT, uR, vT, vR} (S := T) (R := R) :=
  (actualFiniteImageCoefficientProperty (S := T) (R := R)).lift
    (actualFiniteImageCoefficientCompositionBase (T := T) (S := S) (R := R))
    (actualFiniteImageCoefficientCompositionBase_property (T := T) (S := S) (R := R))

/-- **Forgetting the lifted composition retains the original native functor exactly.**
For the same rings and module worlds, native liftCompιIso compares the actual
finite-image composition followed by forgetting with its original underlying
composition functor. No replacement coefficient object is supplied.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
def actualFiniteImageCoefficientCompositionForgetIso :
    actualFiniteImageCoefficientComposition (T := T) (S := S) (R := R) ⋙
        actualFiniteImageCoefficientForget (S := T) (R := R) ≅
      actualFiniteImageCoefficientCompositionBase (T := T) (S := S) (R := R) :=
  (actualFiniteImageCoefficientProperty (S := T) (R := R)).liftCompιIso
    (actualFiniteImageCoefficientCompositionBase (T := T) (S := S) (R := R))
    (actualFiniteImageCoefficientCompositionBase_property (T := T) (S := S) (R := R))

/-- **The actual composition object has the unchanged original coefficient functor.**
For actual structural $F:T\text{-modules}\to S\text{-modules}$ and
$G:S\text{-modules}\to R\text{-modules}$, the lifted object has underlying
functor $G\circ F$, namely ordinary composition of the unchanged functors.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
@[simp]
theorem actualFiniteImageCoefficientComposition_obj
    (F : ActualFiniteImageCoefficient.{uT, uS, vT, vS} (S := T) (R := S))
    (G : ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R)) :
    ((actualFiniteImageCoefficientComposition (T := T) (S := S) (R := R)).obj (F, G)).obj =
      F.obj ⋙ G.obj :=
  rfl

/-- **Composition keeps the actual horizontal coefficient transformations.**
For actual $\theta:F\to F'$ and $\eta:G\to G'$ between the structural coefficient
objects above, the underlying transformation first applies $G$ to $\theta$,
then $\eta$ on $F'$. Native uncurrying retains this order without an invertibility input.

Fix rings $T,S,R$ and actual $F:\mathsf{Mod}_T^{vT}\to\mathsf{Mod}_S^{vS}$,
$G:\mathsf{Mod}_S^{vS}\to\mathsf{Mod}_R^{vR}$, each preserving every cospan limit
and span colimit. The intermediate module world is shared by the composable functors.

Source: derived here.
-/
theorem actualFiniteImageCoefficientComposition_map
    (F F' : ActualFiniteImageCoefficient.{uT, uS, vT, vS} (S := T) (R := S))
    (G G' : ActualFiniteImageCoefficient.{uS, uR, vS, vR} (S := S) (R := R))
    (θ : F ⟶ F') (η : G ⟶ G') :
    ((actualFiniteImageCoefficientComposition (T := T) (S := S) (R := R)).map (θ ×ₘ η)).hom =
      whiskerRight θ.hom G.obj ≫ whiskerLeft F'.obj η.hom :=
  rfl

end ModuleCat
