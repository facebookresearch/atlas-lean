/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.LocalTargetUnitReflection
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The original unit extension characterizes reflection of extension classes

For an exact faithful left adjoint, the original unit inclusion is monic. Its
actual cokernel extension becomes split after applying the left adjoint, with
retraction given by the native counit triangle. This one original extension
detects whether the unit component splits. A split component, in turn, descends
the mapped retraction of every original extension into the same target object.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Faithful] (h : F ⊣ G)

/-- **The actual unit cokernel sequence is short exact.**
Fix abelian $C:\mathrm{Type}\,u_C$ with $\mathrm{Category}^{v_C}$, an independent
category $D:\mathrm{Type}\,u_D$ with $\mathrm{Category}^{v_D}$, faithful $F:C\to D$
and an actual adjunction $h:F\dashv G$. For original $Y:C$, write
$\eta_Y:Y\to GFY$ for the native unit and $q:GFY\to\operatorname{coker}(\eta_Y)$
for its native cokernel projection. The original sequence $(Y\to^{\eta_Y}GFY\to^q
\operatorname{coker}(\eta_Y))$ is short exact: faithfulness earns unit monicity,
and the native cokernel sequence supplies exactness and the epic projection.

Source: derived here. -/
lemma unit_cokernelSequence_shortExact (Y : C) :
    (ShortComplex.cokernelSequence (h.unit.app Y)).ShortExact := by
  letI : Mono (h.unit.app Y) := h.unit_mono_of_L_faithful Y
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
    (by infer_instance) (by infer_instance)

variable [HasExt.{wC} C] [Abelian D] [HasExt.{wD} D]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The native coefficient map kills the actual original unit extension.**
Fix $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with categories of worlds
$v_C,v_D$, abelian structures and native $\mathrm{HasExt}^{w_C},\mathrm{HasExt}^{w_D}$.
Let $F:C\to D$ be exact faithful additive, $G$ an arbitrary right adjoint and
$h:F\dashv G$ the actual adjunction.
For original $Y:C$, let $U_Y=(Y\to^{\eta_Y}GFY\to\operatorname{coker}(\eta_Y))$
be the proved short exact unit sequence. Its native class satisfies
$F_*[U_Y]=0\in\operatorname{Ext}^{1}_D(F\operatorname{coker}(\eta_Y),FY)$.
The actual counit $\varepsilon_{FY}:FGFY\to FY$ retracts $F(\eta_Y)$ by the
native triangle equation. The existing retraction criterion therefore kills the
mapped extension class. No exactness of $G$, fullness or mapped injectivity is used.

Source: derived here. -/
lemma unit_cokernelSequence_extClass_map_zero (Y : C) :
    ((unit_cokernelSequence_shortExact h Y).extClass.mapExactFunctor F :
      Ext.{wD} (F.obj (cokernel (h.unit.app Y))) (F.obj Y) 1) = 0 := by
  rw [Ext.mapExactFunctor_extClass]
  apply (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
    ((unit_cokernelSequence_shortExact h Y).map_of_exact F)).2
  refine ⟨h.counit.app (F.obj Y), ?_⟩
  exact h.left_triangle_components Y

/-- **Splitting the fixed target unit is equivalent to reflection of every original extension.**
Fix $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with categories of worlds
$v_C,v_D$, abelian structures and native $\mathrm{HasExt}^{w_C},\mathrm{HasExt}^{w_D}$.
Let $F:C\to D$ be exact faithful additive, $G$ an arbitrary right adjoint,
$h:F\dashv G$ the actual adjunction and $Y:C$ original. The native unit
$\eta_Y:Y\to GFY$ has an actual retraction if and
only if every original short exact $S=(Y\to^iP\to^pX)$ satisfies
$F_*[S]=0\Longrightarrow[S]=0\in\operatorname{Ext}^{1}_C(X,Y)$.
A retraction $r:GFY\to Y$ descends an actual mapped retraction $u:FP\to FY$
as $\eta_P;G(u);r$. Conversely, apply reflection to the actual unit cokernel
extension, whose mapped class vanishes by the counit triangle. Original or
mapped projectivity, fullness and exactness of $G$ are unnecessary.

Source: derived here. -/
lemma unit_split_iff_reflects_original_extension_classes (Y : C) :
    (∃ r : G.obj (F.obj Y) ⟶ Y, h.unit.app Y ≫ r = 𝟙 Y) ↔
      ∀ {P X : C} (i : Y ⟶ P) (p : P ⟶ X) (w : i ≫ p = 0)
        (hS : (ShortComplex.mk i p w).ShortExact),
        (hS.extClass.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) 1) = 0 →
          hS.extClass = (0 : Ext.{wC} X Y 1) := by
  constructor
  · rintro ⟨r, hr⟩ P X i p w hS he
    have hmap : (hS.map_of_exact F).extClass =
        (0 : Ext.{wD} (F.obj X) (F.obj Y) 1) := by
      simpa only [Ext.mapExactFunctor_extClass] using he
    obtain ⟨u, hu⟩ :=
      (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
        (hS.map_of_exact F)).1 hmap
    have hu' : F.map i ≫ u = F.map (𝟙 Y) := by
      simpa only [Functor.map_id] using hu
    have h₀ := ShortComplex.ShortExact.target_lift_descend_of_target_unit_retract
      F G h.unit r hr i (𝟙 Y) u hu'
    exact (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction hS).2
      ⟨h.unit.app P ≫ G.map u ≫ r, h₀⟩
  · intro hreflect
    apply (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
      (unit_cokernelSequence_shortExact h Y)).1
    exact hreflect (h.unit.app Y) (cokernel.π (h.unit.app Y))
      (cokernel.condition (h.unit.app Y)) (unit_cokernelSequence_shortExact h Y)
      (unit_cokernelSequence_extClass_map_zero h Y)

end CategoryTheory.Adjunction
