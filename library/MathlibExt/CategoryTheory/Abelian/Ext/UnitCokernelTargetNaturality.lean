/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitCokernelExtensionReflection

/-!
# Original target maps transport the actual unit-extension obstruction

The native unit naturality square induces the actual map of its cokernels.
The original extension classes satisfy the native two-sided Yoneda square.
A split unit at the target kills the transported obstruction; splitting descends
along an actual original target retraction, without a global natural retraction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Faithful] (h : F ⊣ G)

/-- **An original target map transports the actual unit-extension classes by the native square.**
Fix abelian $C:\mathrm{Type}\,u_C$ with $\mathrm{Category}^{v_C}$ and native
$\mathrm{HasExt}^{w_C}$, independent $D:\mathrm{Type}\,u_D$ with
$\mathrm{Category}^{v_D}$, faithful $F:C\to D$ and actual $h:F\dashv G$.
For original $f:Y\to Z$, let $U_Y,U_Z$ be the proved unit cokernel sequences.
The actual unit square induces
$\bar f=\operatorname{cokernel.map}(\eta_Y,\eta_Z,f,GF(f))$ and gives
$[U_Y];\operatorname{mk}_0(f)=\operatorname{mk}_0(\bar f);[U_Z]$ in
$\operatorname{Ext}^{1}_C(\operatorname{coker}(\eta_Y),Z)$.
Only native unit naturality, the cokernel projection equation and original
extension-class naturality are used; no exactness of either adjoint is required.

Source: derived here. -/
lemma unit_cokernelSequence_extClass_naturality {Y Z : C} (f : Y ⟶ Z) :
    (unit_cokernelSequence_shortExact h Y).extClass.comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ (cokernel.map (h.unit.app Y) (h.unit.app Z) f (G.map (F.map f))
        (h.unit.naturality f).symm)).comp
          (unit_cokernelSequence_shortExact h Z).extClass (zero_add 1) := by
  exact ShortComplex.ShortExact.extClass_naturality
    (unit_cokernelSequence_shortExact h Y) (unit_cokernelSequence_shortExact h Z)
    { τ₁ := f
      τ₂ := G.map (F.map f)
      τ₃ := cokernel.map (h.unit.app Y) (h.unit.app Z) f (G.map (F.map f))
        (h.unit.naturality f).symm
      comm₁₂ := h.unit.naturality f
      comm₂₃ := by
        dsimp only [ShortComplex.cokernelSequence]
        dsimp only [cokernel.map]
        rw [cokernel.π_desc] }

/-- **A split unit at an original target kills the transported source unit obstruction.**
Fix abelian $C:\mathrm{Type}\,u_C$ with $\mathrm{Category}^{v_C}$ and native
$\mathrm{HasExt}^{w_C}$, independent category $D$ of worlds $u_D,v_D$, faithful
$F:C\to D$, actual $h:F\dashv G$ and original $f:Y\to Z$.
If actual $r_Z:GFZ\to Z$ satisfies $\eta_Z;r_Z=\mathrm{id}_Z$, then the original
unit class satisfies $[U_Y];\operatorname{mk}_0(f)=0$ in
$\operatorname{Ext}^{1}_C(\operatorname{coker}(\eta_Y),Z)$.
The existing retraction criterion kills $[U_Z]$, and the actual unit-cokernel
square transports that zero. The original source class need not vanish.

Source: derived here. -/
lemma unit_cokernelSequence_extClass_postcomp_zero_of_target_retract
    {Y Z : C} (f : Y ⟶ Z) (r : G.obj (F.obj Z) ⟶ Z)
    (hr : h.unit.app Z ≫ r = 𝟙 Z) :
    (unit_cokernelSequence_shortExact h Y).extClass.comp (Ext.mk₀ f) (add_zero 1) =
      (0 : Ext.{wC} (cokernel (h.unit.app Y)) Z 1) := by
  have hz := (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
    (unit_cokernelSequence_shortExact h Z)).2 ⟨r, hr⟩
  rw [unit_cokernelSequence_extClass_naturality, hz, Ext.comp_zero]

/-- **A fixed-target unit retraction descends along an actual original target retraction.**
Fix independent categories $C,D$ of worlds $u_C,v_C,u_D,v_D$, arbitrary
$F:C\to D$, $G:D\to C$ and actual $h:F\dashv G$.
For original $f:Y\to Z$, $s:Z\to Y$ with $f;s=\mathrm{id}_Y$ and actual
$r_Z:GFZ\to Z$ with $\eta_Z;r_Z=\mathrm{id}_Z$, the explicit original map
$r_Y=GF(f);r_Z;s$ satisfies $\eta_Y;r_Y=\mathrm{id}_Y$.
The native unit square at $f$ and the two actual retraction equations prove the
formula. No natural family of retractions, fullness or exactness is assumed.

Source: derived here. -/
lemma unit_retraction_descend_along_original_retract {Y Z : C}
    (f : Y ⟶ Z) (s : Z ⟶ Y) (hs : f ≫ s = 𝟙 Y)
    (r : G.obj (F.obj Z) ⟶ Z) (hr : h.unit.app Z ≫ r = 𝟙 Z) :
    h.unit.app Y ≫ (G.map (F.map f) ≫ r ≫ s) = 𝟙 Y := by
  calc
    h.unit.app Y ≫ (G.map (F.map f) ≫ r ≫ s) =
        (h.unit.app Y ≫ G.map (F.map f)) ≫ r ≫ s := by
      simp only [Category.assoc]
    _ = (f ≫ h.unit.app Z) ≫ r ≫ s := by rw [← h.unit.naturality f]
    _ = f ≫ s := by simp only [Category.assoc, hr, Category.comp_id]
    _ = 𝟙 Y := hs

end CategoryTheory.Adjunction
