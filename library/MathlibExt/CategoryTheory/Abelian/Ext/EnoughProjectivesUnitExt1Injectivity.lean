/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitCokernelExtensionReflection
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# A fixed unit component characterizes all degree-one coefficient injections

Enough projectives in the original category gives the native projective-over
presentation of every original source. A retraction only at the fixed target
unit then reflects zero in that native degree-one model. Conversely, injectivity
for the actual unit cokernel kills its original unit-extension class and forces
the unit component to split. The right adjoint need not be exact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  [EnoughProjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : F ⊣ G)

/-- **A split fixed-target unit makes every native degree-one coefficient map injective.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with categories of
worlds $v_C,v_D$ and native $\mathrm{HasExt}^{w_C},\mathrm{HasExt}^{w_D}$.
Assume native enough projectives in the original $C$, exact additive $F:C\to D$
and actual $h:F\dashv G$ with arbitrary $G$.
For fixed original $Y:C$ and actual $r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$,
the native additive map $\operatorname{Ext}^{1}_C(X,Y)\to
\operatorname{Ext}^{1}_D(FX,FY)$ is injective for every original $X:C$.
The native projective-over object and its epic projection earn the original
kernel presentation; fixed-target lift descent reflects a zero difference of
classes. No mapped projectivity, fullness or exactness of $G$ is assumed.

Source: derived here. -/
lemma coefficient_Ext1_injective_of_split_target_unit {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : h.unit.app Y ≫ r = 𝟙 Y) (X : C) :
    Function.Injective (F.mapExtAddHom X Y 1 :
      Ext.{wC} X Y 1 →+ Ext.{wD} (F.obj X) (F.obj Y) 1) := by
  let S := ShortComplex.kernelSequence (Projective.π X)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact (Projective.π X))
    (by infer_instance) (by infer_instance)
  haveI : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
  intro a b hab
  have hz : ((a - b).mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) 1) = 0 := by
    change (F.mapExtAddHom X Y 1) (a - b) = 0
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp
    ((ShortComplex.ShortExact.projective_model_coefficient_zero_iff_of_target_unit_retract
      F G h.unit r hr hS (a - b)).1 hz)

variable [F.Faithful]

/-- **Splitting one target unit is equivalent to all original degree-one coefficient injections.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with categories of
worlds $v_C,v_D$, native $\mathrm{HasExt}^{w_C},\mathrm{HasExt}^{w_D}$ and native
enough projectives in original $C$. Let $F:C\to D$ be exact faithful additive,
$h:F\dashv G$ actual, $G$ arbitrary and $Y:C$ fixed original.
Then $\eta_Y:Y\to GFY$ has a retraction if and only if
$\operatorname{Ext}^{1}_C(X,Y)\to\operatorname{Ext}^{1}_D(FX,FY)$ is injective for
every original $X:C$. For necessity the original projective models reflect zero.
For sufficiency use $X=\operatorname{coker}(\eta_Y)$: its actual unit
extension has zero mapped class by the counit triangle, so injectivity kills that
original class and the existing retraction criterion splits the unit.
Only the original category has an enough-projectives assumption.

Source: derived here. -/
lemma unit_split_iff_all_Ext1_coefficient_maps_injective (Y : C) :
    (∃ r : G.obj (F.obj Y) ⟶ Y, h.unit.app Y ≫ r = 𝟙 Y) ↔
      ∀ X : C, Function.Injective (F.mapExtAddHom X Y 1 :
        Ext.{wC} X Y 1 →+ Ext.{wD} (F.obj X) (F.obj Y) 1) := by
  constructor
  · rintro ⟨r, hr⟩ X
    exact coefficient_Ext1_injective_of_split_target_unit h r hr X
  · intro hinj
    apply (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
      (unit_cokernelSequence_shortExact h Y)).1
    apply hinj (cokernel (h.unit.app Y))
    simpa only [map_zero] using unit_cokernelSequence_extClass_map_zero h Y

end CategoryTheory.Adjunction
