/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Stages
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Exactness and full faithfulness for Ind extensions

Let `C` and `D` be categories with homs in `Type 0`, and let `T : Ind C ⥤ Ind D` be a left
Kan extension of `b ⋙ Ind.yoneda` along Ind Yoneda for `b : C ⥤ D`. If `b` is fully faithful,
so is `T`.

For the exactness results, assume `C`, `D`, `Ind C`, and `Ind D` are abelian. If `b` preserves
finite limits, so does `T`. If `b` preserves both finite limits and finite colimits, then `T`
also preserves finite colimits.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits ZeroObject

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category.{0} C] [Category.{0} D] {b : C ⥤ D}
  (T : Ind C ⥤ Ind D) (α : b ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T) [T.IsLeftKanExtension α]

attribute [local instance] presentable Cardinal.fact_isRegular_aleph0

section

variable [Abelian C] [Abelian D] [Abelian (Ind C)] [Abelian (Ind D)]

private lemma pair_lift {X Y : Ind C} (f : X ⟶ Y) :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsFiltered I) (F G : I ⥤ C) (u : F ⟶ G),
      Nonempty (parallelPair u 0 ⋙ Ind.lim I ≅ parallelPair f 0) := by
  obtain ⟨I, _, _, F, G, u, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
  refine ⟨I, inferInstance, inferInstance, F, G, u, ⟨(parallelPairIsoMk (Arrow.leftFunc.mapIso e)
    (Arrow.rightFunc.mapIso e) ?_ ?_).symm⟩⟩
  · exact (Arrow.w_mk e.hom).symm
  · change 0 ≫ _ = _ ≫ (Ind.lim I).map (0 : F ⟶ G)
    rw [Functor.map_zero, zero_comp, comp_zero]

include α in
/-- Suppose `C`, `D`, `Ind C`, and `Ind D` are abelian. If `b : C ⥤ D` preserves finite
limits, the left Kan extension of `b ⋙ Ind.yoneda` along Ind Yoneda preserves finite
limits. -/
public theorem left_exact [PreservesFiniteLimits b] : PreservesFiniteLimits T := by
  have := unit_invertible T α
  have : T.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object
      (T.mapIso Ind.yoneda.mapZeroObject.symm ≪≫ (asIso α).symm.app 0 ≪≫
        (b ⋙ Ind.yoneda).mapZeroObject)
  have h {X Y : Ind C} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) T := by
    obtain ⟨I, _, _, F, G, u, ⟨e⟩⟩ := pair_lift f
    let L := (Functor.whiskeringRight I C D).obj b ⋙ Ind.lim I
    have : PreservesLimitsOfShape WalkingParallelPair L := by unfold L; infer_instance
    have : PreservesLimitsOfShape WalkingParallelPair (Ind.lim I ⋙ T) :=
      preservesLimitsOfShape_of_natIso (show L ≅ _ from stages T α I)
    have : PreservesLimit (parallelPair u 0 ⋙ Ind.lim I) T :=
      preservesLimit_of_preserves_limit_cone
        (isLimitOfPreserves (Ind.lim I) (limit.isLimit (parallelPair u 0)))
        (isLimitOfPreserves (Ind.lim I ⋙ T) (limit.isLimit (parallelPair u 0)))
    exact preservesLimit_of_iso_diagram T e
  exact T.preservesFiniteLimits_of_preservesKernels

include α in
/-- Suppose `C`, `D`, `Ind C`, and `Ind D` are abelian. If `b : C ⥤ D` preserves finite
limits and finite colimits, the left Kan extension of `b ⋙ Ind.yoneda` along Ind Yoneda
preserves finite colimits. -/
public theorem right_exact [PreservesFiniteLimits b] [PreservesFiniteColimits b] :
    PreservesFiniteColimits T := by
  have := left_exact T α
  have h {X Y : Ind C} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) T := by
    obtain ⟨I, _, _, F, G, u, ⟨e⟩⟩ := pair_lift f
    let L := (Functor.whiskeringRight I C D).obj b ⋙ Ind.lim I
    have : PreservesColimitsOfShape WalkingParallelPair L := by unfold L; infer_instance
    have : PreservesColimitsOfShape WalkingParallelPair (Ind.lim I ⋙ T) :=
      preservesColimitsOfShape_of_natIso (show L ≅ _ from stages T α I)
    have : PreservesColimit (parallelPair u 0 ⋙ Ind.lim I) T :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves (Ind.lim I) (colimit.isColimit (parallelPair u 0)))
        (isColimitOfPreserves (Ind.lim I ⋙ T) (colimit.isColimit (parallelPair u 0)))
    exact preservesColimit_of_iso_diagram T e
  exact T.preservesFiniteColimits_of_preservesCokernels

end

include α in
/-- Given a left Kan extension `T` of `b ⋙ Ind.yoneda` along Ind Yoneda, a map from
a represented object to `T.obj Y` factors through the object represented by `b`
applied to some stage of the chosen presentation of `Y`. -/
public lemma factor_stage (A : D) (Y : Ind C) (f : Ind.yoneda.obj A ⟶ T.obj Y) :
    ∃ (i : Y.presentation.I) (g : A ⟶ b.obj (Y.presentation.F.obj i))
      (s : Ind.yoneda.obj (b.obj (Y.presentation.F.obj i)) ⟶ T.obj Y),
      Ind.yoneda.map g ≫ s = f := by
  let F := Y.presentation.F
  let e : colimit (F ⋙ b ⋙ Ind.yoneda) ≅ T.obj Y :=
    (stages T α Y.presentation.I).app F ≪≫ T.mapIso Y.colimitPresentationCompYoneda
  obtain ⟨i, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (colimit.isColimit (F ⋙ b ⋙ Ind.yoneda)) (f ≫ e.inv)
  refine ⟨i, Ind.yoneda.preimage g, colimit.ι (F ⋙ b ⋙ Ind.yoneda) i ≫ e.hom, ?_⟩
  rw [Functor.map_preimage, ← Category.assoc]
  exact (congrArg (· ≫ e.hom) hg).trans (by simp)

section

variable [b.Full] [b.Faithful]

omit [b.Full] [b.Faithful] in
include α in
private lemma fp_target (A : C) :
    IsFinitelyPresentable.{0} (T.obj (Ind.yoneda.obj A)) := by
  have := unit_invertible T α
  have : IsFinitelyPresentable.{0} ((b ⋙ Ind.yoneda).obj A) := presentable _
  exact isCardinalPresentable_of_iso ((asIso α).app A) _

omit [b.Full] in
include α in
private lemma inj_rep (A : C) (Y : Ind C) :
    Function.Injective (fun f : Ind.yoneda.obj A ⟶ Y => T.map f) := by
  have := unit_invertible T α
  have := Functor.Faithful.of_iso (asIso α)
  let F := Y.presentation.F ⋙ Ind.yoneda
  let e := Y.colimitPresentationCompYoneda
  have := preserves_presentation T α Y.presentation.F
  have := fp_target T α A
  intro f g h
  obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit F)
    (f ≫ e.inv)
  obtain ⟨j, q, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit F)
    (g ≫ e.inv)
  change T.map f = T.map g at h
  have he : T.map p ≫ T.map ((colimit.cocone F).ι.app i) =
      T.map q ≫ T.map ((colimit.cocone F).ι.app j) := by
    rw [← T.map_comp, ← T.map_comp, hp, hq, T.map_comp, T.map_comp, h]
  obtain ⟨l, u, v, hl⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (isColimitOfPreserves T (colimit.isColimit F)) (i := i) (j := j) (T.map p) (T.map q) he
  have h' : p ≫ F.map u = q ≫ F.map v := by
    have hh : T.map (p ≫ F.map u) = T.map (q ≫ F.map v) := by
      rw [T.map_comp, T.map_comp]
      exact hl
    obtain ⟨a, ha⟩ := Ind.yoneda.map_surjective (p ≫ F.map u)
    obtain ⟨b', hb⟩ := Ind.yoneda.map_surjective (q ≫ F.map v)
    rw [← ha, ← hb] at hh ⊢
    rw [(Ind.yoneda ⋙ T).map_injective hh]
  apply (cancel_mono e.inv).mp
  rw [← hp, ← hq, ← (colimit.cocone F).w u, ← (colimit.cocone F).w v,
    ← Category.assoc, ← Category.assoc, h']

omit [b.Faithful] in
include α in
private lemma surj_rep (A : C) (Y : Ind C) (f : T.obj (Ind.yoneda.obj A) ⟶ T.obj Y) :
    ∃ g : Ind.yoneda.obj A ⟶ Y, T.map g = f := by
  have := unit_invertible T α
  have := Functor.Full.of_iso (asIso α)
  let F := Y.presentation.F ⋙ Ind.yoneda
  let e := Y.colimitPresentationCompYoneda
  have := preserves_presentation T α Y.presentation.F
  have := fp_target T α A
  obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves T (colimit.isColimit F)) (f ≫ T.map e.inv)
  obtain ⟨g, hg⟩ := (Ind.yoneda ⋙ T).map_surjective p
  refine ⟨Ind.yoneda.map g ≫ (colimit.cocone F).ι.app i ≫ e.hom, ?_⟩
  change T.map (Ind.yoneda.map g) = p at hg
  change p ≫ T.map ((colimit.cocone F).ι.app i) = _ at hp
  rw [T.map_comp, T.map_comp, hg, ← Category.assoc, hp]
  simp

include α in
/-- The left Kan extension along Ind Yoneda of a fully faithful functor followed by
target Ind Yoneda is full and faithful. -/
public theorem fully_faithful : T.Full ∧ T.Faithful := by
  have ft : T.Faithful := by
    constructor
    intro X Y f g h
    apply (cancel_epi X.colimitPresentationCompYoneda.hom).mp
    apply colimit.hom_ext
    intro i
    apply inj_rep T α (X.presentation.F.obj i) Y
    simp only [Functor.map_comp, h]
  refine ⟨⟨?_⟩, ft⟩
  intro X Y f
  let F := X.presentation.F ⋙ Ind.yoneda
  let e := X.colimitPresentationCompYoneda
  have := preserves_presentation T α X.presentation.F
  choose g hg using fun i => surj_rep T α (X.presentation.F.obj i) Y
    (T.map (colimit.ι F i) ≫ T.map e.hom ≫ f)
  let c : Cocone F :=
    { pt := Y
      ι :=
        { app := g
          naturality := by
            intro i j a
            apply T.map_injective
            rw [Functor.const_obj_map]
            erw [Category.comp_id, T.map_comp, hg, hg,
              ← Category.assoc, ← T.map_comp, colimit.w] } }
  refine ⟨e.inv ≫ colimit.desc F c, ?_⟩
  apply (cancel_epi (T.map e.hom)).mp
  rw [← T.map_comp, e.hom_inv_id_assoc]
  apply (isColimitOfPreserves T (colimit.isColimit F)).hom_ext
  intro i
  change T.map (colimit.ι F i) ≫ _ = T.map (colimit.ι F i) ≫ _
  rw [← T.map_comp, colimit.ι_desc]
  exact hg i

end

include α in
/-- For a fully faithful functor `b`, an Ind object whose chosen presentation consists
of objects in its essential image belongs to the essential image of the extension
of `b` followed by target Ind Yoneda. -/
public theorem lift_presentation [b.Full] [b.Faithful] (Y : Ind D)
    (h : ∀ i, b.essImage (Y.presentation.F.obj i)) : T.essImage Y := by
  let F := Functor.essImage.liftFunctor Y.presentation.F b h
  let e : F ⋙ b ≅ Y.presentation.F := Functor.essImage.liftFunctorCompIso _ _ _
  refine ⟨(Ind.lim _).obj F, ⟨?_⟩⟩
  exact ((stages T α Y.presentation.I).app F).symm ≪≫
    (Ind.lim _).mapIso e ≪≫ Y.colimitPresentationCompYoneda

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
