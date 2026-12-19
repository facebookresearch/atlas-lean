/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RelativeCoefficientKernelRepresentatives

/-!
# Fixed-target unit retractions descend lifts and reflect original Ext model classes

A natural unit from the original identity through an exact coefficient and an
arbitrary return functor needs a retraction only at the fixed target object.
Its two original naturality squares descend an actual target lift. The earned
original projective presentation then reflects every degree-one class into that
target. No global natural return map or exactness of the return functor is needed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  (F : C ⥤ D) (G : D ⥤ C) (η : 𝟭 C ⟶ F ⋙ G)

/-- **A natural unit with an actual fixed-target retraction descends a target lift.**
Fix independent categories $C,D$ with worlds $u_C,v_C,u_D,v_D$, arbitrary
$F:C\to D$, $G:D\to C$, and actual natural $\eta:\mathrm{Id}_C\to FG$.
For original $Y:C$, let actual $r:GFY\to Y$ satisfy $\eta_Y;r=\mathrm{id}_Y$.
If original $i:K\to P$, $f:K\to Y$ and actual $u:FP\to FY$ satisfy
$F(i);u=F(f)$, then $u_0=\eta_P;G(u);r$ satisfies $i;u_0=f$.
The unit's original squares at $i,f$ and the single target retraction equation
prove the formula. No global natural retraction, exactness, fullness or desired
lift is assumed.

Source: derived here. -/
lemma target_lift_descend_of_target_unit_retract {K P Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (i : K ⟶ P) (f : K ⟶ Y) (u : F.obj P ⟶ F.obj Y)
    (hu : F.map i ≫ u = F.map f) :
    i ≫ (η.app P ≫ G.map u ≫ r) = f := by
  have hi : i ≫ η.app P = η.app K ≫ G.map (F.map i) := η.naturality i
  have hf : f ≫ η.app Y = η.app K ≫ G.map (F.map f) := η.naturality f
  calc
    i ≫ (η.app P ≫ G.map u ≫ r) = (i ≫ η.app P) ≫ G.map u ≫ r := by
      simp only [Category.assoc]
    _ = η.app K ≫ G.map (F.map i ≫ u) ≫ r := by
      simp only [hi, Functor.map_comp, Category.assoc]
    _ = η.app K ≫ G.map (F.map f) ≫ r := by rw [hu]
    _ = (f ≫ η.app Y) ≫ r := by simp only [hf, Category.assoc]
    _ = f := by rw [Category.assoc, hr, Category.comp_id]

variable [Abelian C] [HasExt.{wC} C] [Abelian D] [HasExt.{wD} D]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **A split target unit reflects every original projective-model degree-one class.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, arbitrary $G:D\to C$ and actual natural $\eta:\mathrm{Id}_C\to FG$.
For a fixed original $Y:C$, let actual $r:GFY\to Y$ satisfy
$\eta_Y;r=\mathrm{id}_Y$. For original short exact $S=(K\to P\to X)$ with
native projective original $P$ and $e\in\operatorname{Ext}^1(X,Y)$,
$\operatorname{Ext}(F)(e)=0$ if and only if $e=0$.
The original projective model earns a representative $f:K\to Y$; a zero
coefficient image earns a target lift, which the explicit fixed-target unit
formula descends. Native original boundary composition kills the lifted class.
No global return map, exactness of $G$, fullness, mapped projectivity or expected
Ext isomorphism is assumed.

Source: derived here. -/
lemma projective_model_coefficient_zero_iff_of_target_unit_retract
    {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    (e : Ext.{wC} S.X₃ Y 1) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔ e = 0 := by
  constructor
  · intro he
    obtain ⟨f, hf, u, hu⟩ := (coefficient_kernel_iff_projective_model_target_lift hS F e).1 he
    let u₀ := η.app S.X₂ ≫ G.map u ≫ r
    have hu₀ : S.f ≫ u₀ = f := target_lift_descend_of_target_unit_retract F G η r hr S.f f u hu
    have hlift : (Ext.mk₀ S.f).comp (Ext.mk₀ u₀) (zero_add 0) = Ext.mk₀ f := by
      rw [Ext.mk₀_comp_mk₀, hu₀]
    have hz := hS.extClass_comp_assoc (Ext.mk₀ u₀) (h := (show 1 + 0 = 1 by decide))
    rw [hlift] at hz
    exact hf.symm.trans hz
  · intro he
    rw [he, Ext.mapExactFunctor_zero]

/-- **A genuine lost projective-model class obstructs every retraction of the fixed target unit.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
arbitrary $G$ and actual natural $\eta:\mathrm{Id}_C\to FG$.
For original short exact $S=(K\to P\to X)$ with native projective $P$,
fixed original $Y$, and actual nonzero $e\in\operatorname{Ext}^1(X,Y)$ whose
native coefficient image is zero, no $r:GFY\to Y$ has $\eta_Y;r=\mathrm{id}_Y$.
Any such actual target retraction would apply the proved reflection criterion
and kill the original class. No unit nonsplitting, fullness or mapped-projective
outcome is assumed.

Source: derived here. -/
lemma target_unit_no_retraction_of_nonzero_lost_projective_model_class
    {Y : C} {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    (e : Ext.{wC} S.X₃ Y 1) (he : e ≠ 0)
    (hF : (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0) :
    ¬ ∃ r : G.obj (F.obj Y) ⟶ Y, η.app Y ≫ r = 𝟙 Y := by
  rintro ⟨r, hr⟩
  exact he ((projective_model_coefficient_zero_iff_of_target_unit_retract F G η r hr hS e).1 hF)

end CategoryTheory.ShortComplex.ShortExact
