/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.LocalTargetRetractComponentReflection

/-!
# Actual local retract data detect original coefficient comparison failures

For original coefficient image F(f), local target inclusion/retraction components
need naturality only on arrows into F(X) to reflect mono, or out of F(Y)
to reflect epi. Their actual retract equation earns original-arrow recovery and
Hom-map injectivity. The native comparison obstruction then persists after E,
with no full natural retract/faithfulness, target preservation or expected
kernel/cokernel-model outcome assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD uK vK

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} [Category.{vK} K] [Abelian K]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (E : D ⥤ K) [E.PreservesZeroMorphisms] (U : K ⥤ D)
  {X Y : C} (f : X ⟶ Y)

/-- **Actual local target inclusion/retraction data preserve original-mono comparison failure.**
For original mono f and F(f) nonmono, i_Z and r_X need only the
actual retract equation at F(X) and local inclusion naturality on maps into
F(X). These structural data earn Hom-map injectivity, so the native kernel
comparison after F⋙E cannot be epi, without global target reflection assumptions.

Source: derived here.
-/
theorem kernelComparison_not_epi_of_local_target_retract [Mono f] [HasKernel f]
    (i : ∀ Z : D, Z ⟶ U.obj (E.obj Z))
    (rX : U.obj (E.obj (F.obj X)) ⟶ F.obj X)
    (hir : i (F.obj X) ≫ rX = 𝟙 _)
    (hn : ∀ {Z : D} (h : Z ⟶ F.obj X), h ≫ i (F.obj X) = i Z ≫ U.map (E.map h))
    (hF : ¬ Mono (F.map f)) : ¬ Epi (kernelComparison f (F ⋙ E)) :=
  kernelComparison_not_epi_of_local_target_injective F E f
    (local_target_retract_injective_into E U i rX hir hn) hF

/-- **Actual local target section/retraction data preserve original-epi comparison failure.**
For original epi f and F(f) non-epi, fixed i_Y and original r_Z need
only the retract equation at F(Y) and local retraction naturality on maps
out of F(Y). They earn local Hom-map injectivity, so the actual native
cokernel comparison after F⋙E is nonmono without global target faithfulness.

Source: derived here.
-/
theorem cokernelComparison_not_mono_of_local_target_retract [Epi f] [HasCokernel f]
    (iY : F.obj Y ⟶ U.obj (E.obj (F.obj Y)))
    (r : ∀ Z : D, U.obj (E.obj Z) ⟶ Z)
    (hir : iY ≫ r (F.obj Y) = 𝟙 _)
    (hn : ∀ {Z : D} (h : F.obj Y ⟶ Z), U.map (E.map h) ≫ r Z = r (F.obj Y) ≫ h)
    (hF : ¬ Epi (F.map f)) : ¬ Mono (cokernelComparison f (F ⋙ E)) :=
  cokernelComparison_not_mono_of_local_target_injective F E f
    (local_target_retract_injective_out E U iY r hir hn) hF

end CategoryTheory.Limits
