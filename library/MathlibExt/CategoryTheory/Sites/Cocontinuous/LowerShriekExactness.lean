/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/CategoryTheory/Sites/Cocontinuous/LowerShriekExactness.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Upstream project authors: Kenny Lau, Brian Nugent, Ashvin A. Swaminathan, Yunzhou Xie.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import MathlibExt.CategoryTheory.Abelian.PseudofilteredColimits
public import MathlibExt.CategoryTheory.Filtered.SpanCoconesEquivalence
public import MathlibExt.CategoryTheory.Sites.Presheaf.StructuredArrowCompletion

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Exactness of lower shriek on abelian sheaves

Let `u : C ⥤ D` be a continuous functor between sites. If `C` has fibre products and equalizers
and `u` preserves them, then lower shriek from abelian sheaves on `C` to abelian sheaves on `D`
preserves finite limits. Independently of those hypotheses, lower shriek preserves finite
colimits. Together these say that lower shriek is exact.

## Main results

* `CategoryTheory.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer`: colimits of a
  shape in which spans are completed to commutative squares and parallel pairs are coequalized
  are exact in an abelian category satisfying `AB5`.
* `CategoryTheory.Sites.LowerShriek.gShriek_preservesFiniteLimits`: lower shriek preserves finite
  limits.
* `CategoryTheory.Sites.LowerShriek.gShriek_preservesFiniteColimits`: lower shriek preserves finite
  colimits.

## References

* [Stacks Project, Tag 04BH](https://stacks.math.columbia.edu/tag/04BH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w vA uA vC vD uC uD

namespace CategoryTheory.Sites.LowerShriek

/-- A shape in which every span is completed by a commutative square and every parallel pair is
coequalized has exact colimits in an abelian category satisfying `AB5`. -/
theorem hasExactColimitsOfShape_of_span_and_coequalizer
    {J : Type uC} [Category.{vC} J] {A : Type uA} [Category.{vA} A]
    [UnivLE.{uC, vA}] [UnivLE.{vC, vA}]
    [HasColimitsOfShape J A]
    [Abelian A] [Limits.HasColimitsOfSize.{vA, vA} A] [AB5OfSize.{vA, vA} A]
    (hspan : ∀ (x y z : J) (f : x ⟶ y) (g : x ⟶ z),
      ∃ (W : J) (a : y ⟶ W) (b : z ⟶ W), f ≫ a = g ≫ b)
    (hpar : ∀ (x y : J) (f g : x ⟶ y),
      ∃ (W : J) (a : y ⟶ W), f ≫ a = g ≫ a) : HasExactColimitsOfShape J A := by
  have : LocallySmall.{vA} J := locallySmall_of_univLE J
  let e := (ShrinkHoms.equivalence J).trans
    (Shrink.equivalence.{vA, vA} (ShrinkHoms.{uC} J))
  have : HasExactColimitsOfShape (Shrink.{vA} (ShrinkHoms.{uC} J)) A :=
    hasExactColimitsOfShape_of_isPseudofiltered (hasSpanCocone_of_equivalence e hspan)
      (hasCoequalizingHom_of_equivalence e hpar)
  exact HasExactColimitsOfShape.of_domain_equivalence A e.symm


private theorem preservesFiniteLimits_lan_ab
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u]
    [∀ F : Cᵒᵖ ⥤ Ab.{w}, u.op.HasPointwiseLeftKanExtension F] :
    PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ Ab.{w}) ⥤ (Dᵒᵖ ⥤ Ab.{w})) := by
  let U := AddCommGrpCat.uliftFunctor.{max (max uC vD) vC, w}
  let R₁ := (Functor.whiskeringRight Cᵒᵖ Ab.{w} Ab.{max w (max (max uC vD) vC)}).obj U
  let R₂ := (Functor.whiskeringRight Dᵒᵖ Ab.{w} Ab.{max w (max (max uC vD) vC)}).obj U
  have : U.PreservesPointwiseLeftKanExtensions u.op := fun F ↦ by infer_instance
  have : ∀ F : Cᵒᵖ ⥤ Ab.{max w (max (max uC vD) vC)},
      u.op.HasPointwiseLeftKanExtension F := by infer_instance
  haveI : PreservesFiniteLimits
      (u.op.lan : (Cᵒᵖ ⥤ Ab.{max w (max (max uC vD) vC)}) ⥤
        (Dᵒᵖ ⥤ Ab.{max w (max (max uC vD) vC)})) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{max w (max (max uC vD) vC)}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation _ I
    intro Y
    let E := Ab.{max w (max (max uC vD) vC)}
    have := Limits.hasColimitsOfSizeShrink.{vC, max uC vD,
      max w (max (max uC vD) vC), max w (max (max uC vD) vC)} E
    have := Limits.hasColimitsOfSizeShrink.{max uC vD, max uC vD,
      max w (max (max uC vD) vC), max w (max (max uC vD) vC)} E
    have := Limits.hasColimitsOfSizeShrink.{max vC (max uC vD), max uC vD,
      max w (max (max uC vD) vC), max w (max (max uC vD) vC)} E
    have := AB5OfSize_shrink.{vC, max uC vD,
      max w (max (max uC vD) vC), max w (max (max uC vD) vC)} E
    have := AB5OfSize_shrink.{max uC vD, max uC vD,
      max w (max (max uC vD) vC), max w (max (max uC vD) vC)} E
    have : HasExactColimitsOfShape (StructuredArrow (Y.unop) u)ᵒᵖ E :=
      hasExactColimitsOfShape_of_span_and_coequalizer (A := E)
        (structuredArrow_op_span_and_parallelPair_completion u Y.unop).1
          (structuredArrow_op_span_and_parallelPair_completion u Y.unop).2
    have : HasExactColimitsOfShape (CostructuredArrow u.op Y) E :=
      HasExactColimitsOfShape.of_domain_equivalence _
        (structuredArrowOpEquivalence u Y.unop)
    let p := CostructuredArrow.proj u.op Y
    let W : (Cᵒᵖ ⥤ E) ⥤ (CostructuredArrow u.op Y ⥤ E) :=
      (Functor.whiskeringLeft _ _ E).obj p
    let T : (CostructuredArrow u.op Y ⥤ E) ⥤ E := colim
    let L : (Cᵒᵖ ⥤ E) ⥤ (Dᵒᵖ ⥤ E) := u.op.lan
    let V : (Dᵒᵖ ⥤ E) ⥤ E := (evaluation Dᵒᵖ E).obj Y
    let χ (F : Cᵒᵖ ⥤ E) : (L.obj F).obj Y ≅ colimit (p ⋙ F) :=
      u.op.leftKanExtensionObjIsoColimit F Y
    have e : W ⋙ T ≅ L ⋙ V := by
      refine NatIso.ofComponents (fun F => (χ F).symm) ?_
      intro F F' f
      change colimMap (Functor.whiskerLeft p f) ≫ (χ F').inv =
        (χ F).inv ≫ (L.map f).app Y
      apply colimit.hom_ext
      intro j
      let i := colimit.ι (p ⋙ F) j
      let uF := (u.op.leftKanExtensionUnit F).app j.left
      let uF' := (u.op.leftKanExtensionUnit F').app j.left
      let g := (L.obj F).map j.hom
      let g' := (L.obj F').map j.hom
      let a := (L.map f).app Y
      let b := (L.map f).app (u.op.obj j.left)
      have hunit : f.app j.left ≫ uF' = uF ≫ b :=
        congr_app (u.op.lanUnit.naturality f) j.left
      have hnat : g ≫ a = b ≫ g' := (L.map f).naturality j.hom
      have hι : colimit.ι (p ⋙ F') j ≫ (χ F').inv = uF' ≫ g' :=
        u.op.ι_leftKanExtensionObjIsoColimit_inv F' Y j
      have hl : i ≫ colimMap (Functor.whiskerLeft p f) ≫ (χ F').inv =
          f.app j.left ≫ uF' ≫ g' :=
        (ι_colimMap_assoc (Functor.whiskerLeft p f) j (χ F').inv).trans
          (congrArg (fun m => f.app j.left ≫ m) hι)
      have hr : i ≫ (χ F).inv ≫ a = uF ≫ g ≫ a :=
        u.op.ι_leftKanExtensionObjIsoColimit_inv_assoc F Y j a
      have hm : f.app j.left ≫ uF' ≫ g' = uF ≫ g ≫ a :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun m => m ≫ g') hunit).trans
            ((Category.assoc _ _ _).trans (congrArg (fun m => uF ≫ m) hnat.symm)))
      exact hl.trans (hm.trans hr.symm)
    haveI : PreservesLimitsOfShape I (W ⋙ T) := by
      change PreservesLimitsOfShape I ((Functor.whiskeringLeft _ _ E).obj p ⋙ colim)
      infer_instance
    exact preservesLimitsOfShape_of_natIso e
  haveI : PreservesFiniteLimits R₁ := by
    constructor
    intro I _ _
    exact whiskeringRight_preservesLimitsOfShape (C := Cᵒᵖ) (J := I) U
  haveI : PreservesFiniteLimits (R₁ ⋙
      (u.op.lan : (Cᵒᵖ ⥤ Ab.{max w (max (max uC vD) vC)}) ⥤
        (Dᵒᵖ ⥤ Ab.{max w (max (max uC vD) vC)}))) := comp_preservesFiniteLimits R₁ _
  haveI : PreservesFiniteLimits
      ((u.op.lan : (Cᵒᵖ ⥤ Ab.{w}) ⥤ (Dᵒᵖ ⥤ Ab.{w})) ⋙ R₂) :=
    preservesFiniteLimits_of_natIso (Functor.lanCompIsoOfPreserves U u.op).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ R₂

/-- If a continuous functor between sites has a source with fibre products and equalizers which
it preserves, then lower shriek on abelian sheaves preserves finite limits. -/
@[instance]
public theorem gShriek_preservesFiniteLimits
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [HasPullbacks C] [HasEqualizers C]
    [PreservesLimitsOfShape WalkingCospan u]
    [PreservesLimitsOfShape WalkingParallelPair u]
    [∀ F : Cᵒᵖ ⥤ Ab.{w}, u.op.HasPointwiseLeftKanExtension F]
    [HasSheafify K Ab.{w}] :
    PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback u Ab.{w} J K) := by
  let L : (Cᵒᵖ ⥤ Ab.{w}) ⥤ (Dᵒᵖ ⥤ Ab.{w}) := u.op.lan
  haveI : PreservesFiniteLimits L := preservesFiniteLimits_lan_ab u
  haveI : PreservesFiniteLimits (L ⋙ presheafToSheaf K Ab.{w}) :=
    comp_preservesFiniteLimits L (presheafToSheaf K Ab.{w})
  change PreservesFiniteLimits
    (sheafToPresheaf J Ab.{w} ⋙ L ⋙ presheafToSheaf K Ab.{w})
  exact comp_preservesFiniteLimits (sheafToPresheaf J Ab.{w}) (L ⋙ presheafToSheaf K Ab.{w})

/-- Lower shriek along a continuous functor `u` preserves finite colimits, for sheaves valued in
any category `A` for which the left Kan extensions along `u.op` and weak sheafification on the
target site exist. -/
@[instance]
public theorem gShriek_preservesFiniteColimits
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (A : Type uA) [Category.{vA} A]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]
    [HasWeakSheafify K A] :
    PreservesFiniteColimits
      (Functor.sheafPullbackConstruction.sheafPullback u A J K) := by
  have := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u A J K).isLeftAdjoint
  infer_instance

end CategoryTheory.Sites.LowerShriek

end
