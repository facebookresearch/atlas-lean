/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndZeroYoneda

/-!
# Original degree-zero coefficient modules and Coyoneda

Let $\mathcal C$ be a category, $\mathcal D$ abelian with Ext in its hom-set universe,
$F:\mathcal C\to\mathcal D$ arbitrary and $\theta:A\to\operatorname{End}(F)$ a ring map.
The existing intrinsic degree-zero comparison with module-valued Coyoneda restricts
along the original coefficient evaluation at $X$.

It identifies $\operatorname{Ext}^0(F(X),Y)$ with the original morphisms $F(X)\to Y$,
retaining both comparison directions. The coefficient acts by original source
precomposition, and target maps act by original postcomposition. No exactness or
additivity of $F$ is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{v'} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)

/-- **The original coefficient module-valued Coyoneda target.** For an arbitrary
functor $F$ into an abelian category and a ring map $\theta:A\to\operatorname{End}(F)$,
the existing source-End Coyoneda target restricts along original coefficient evaluation.

Source: derived here.
-/
def coefficientCoyonedaTargetFunctor : D ⥤ ModuleCat.{v'} Aᵐᵒᵖ :=
  preadditiveCoyonedaObj (F.obj X) ⋙ ModuleCat.restrictScalars
    ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op

/-- **The existing degree-zero comparison after coefficient restriction.** For
arbitrary $F$ and a coefficient ring map $\theta$, the original intrinsic Ext-zero
comparison gives a coefficient-linear natural isomorphism to the existing Coyoneda target.

Source: derived here.
-/
def coefficientExtZeroCoyonedaIso :
    F.coefficientExtTargetFunctor θ X 0 ≅ F.coefficientCoyonedaTargetFunctor θ X :=
  Functor.isoWhiskerRight (Ext.SourceEnd.zeroFunctorIsoCoyoneda (F.obj X))
    (ModuleCat.restrictScalars ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op)

/-- **The original morphism is read.** For an arbitrary $F$, a coefficient ring
map $\theta$ and $f:F(X)\to Y$, the existing coefficient-linear degree-zero comparison
sends the original class $\operatorname{mk}_0(f)$ to $f$.

Source: derived here.
-/
theorem coefficientExtZeroCoyonedaIso_mk₀ (Y : D) (f : F.obj X ⟶ Y) :
    (F.coefficientExtZeroCoyonedaIso θ X).hom.app Y (Ext.mk₀ f) = f :=
  Ext.SourceEnd.zeroFunctorIsoCoyoneda_mk₀ (F.obj X) Y f

/-- **The original inverse morphism class.** For arbitrary $F$ and a coefficient
ring map $\theta$, the inverse degree-zero coefficient comparison sends each original
morphism $f:F(X)\to Y$ to its original Ext class $\operatorname{mk}_0(f)$.

Source: derived here.
-/
theorem coefficientExtZeroCoyonedaIso_inv (Y : D) (f : F.obj X ⟶ Y) :
    (F.coefficientExtZeroCoyonedaIso θ X).inv.app Y f = Ext.mk₀ f := by
  have h := ConcreteCategory.congr_hom
    ((F.coefficientExtZeroCoyonedaIso θ X).app Y).hom_inv_id (Ext.mk₀ f)
  change (F.coefficientExtZeroCoyonedaIso θ X).inv.app Y
    ((F.coefficientExtZeroCoyonedaIso θ X).hom.app Y (Ext.mk₀ f)) = Ext.mk₀ f at h
  rw [coefficientExtZeroCoyonedaIso_mk₀] at h
  exact h

/-- **Original coefficient action on morphisms.** For arbitrary $F$, a coefficient
ring map $\theta$ and an original morphism $f:F(X)\to Y$, the restricted source
coefficient $a$ acts by the original composite $(\theta(a))_X$ followed by $f$.

Source: derived here.
-/
theorem coefficientCoyonedaTargetFunctor_smul (Y : D) (a : Aᵐᵒᵖ)
    (f : F.obj X ⟶ Y) :
    a • (show (F.coefficientCoyonedaTargetFunctor θ X).obj Y from f) =
      (θ a.unop).asHom.app X ≫ f := by
  have h := ((F.coefficientExtZeroCoyonedaIso θ X).hom.app Y).hom.map_smul a (Ext.mk₀ f)
  rw [coefficientExtTargetFunctor_smul, Ext.mk₀_comp_mk₀,
    coefficientExtZeroCoyonedaIso_mk₀, coefficientExtZeroCoyonedaIso_mk₀] at h
  exact h.symm

end CategoryTheory.Functor
