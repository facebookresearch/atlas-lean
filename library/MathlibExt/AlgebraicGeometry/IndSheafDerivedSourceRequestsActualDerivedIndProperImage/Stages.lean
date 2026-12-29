/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualIndProperImageSource
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.ConeCategory

/-!
# Filtered presentations and the Ind Yoneda embedding

The categories have homs in `Type 0` and may have a larger universe of objects.
Represented objects are finitely presentable. A small filtered presentation gives a
final diagram in the comma category computing the pointwise left Kan extension.
This describes the extension on presentations and on morphisms between diagrams
with the same index category.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits Opposite IndSheafKanExtensions

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
  {I : Type} [SmallCategory I] [IsFiltered I]

private def evaluationIso (B : C) :
    coyoneda.obj (op (Ind.yoneda.obj B)) ≅
      Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type 0)).obj (op B) := by
  refine NatIso.ofComponents (fun M => Equiv.toIso ?_) ?_
  · exact Ind.inclusion.fullyFaithful.homEquiv.trans
      ((Iso.homCongr (Ind.yonedaCompInclusion.app B) (Iso.refl _)).trans yonedaEquiv)
  · intro M N f
    ext g
    change yonedaEquiv ((Ind.yonedaCompInclusion.app B).inv ≫
      (Ind.inclusion C).map (g ≫ f) ≫ 𝟙 _) =
        ((Ind.inclusion C).map f).app (op B)
          (yonedaEquiv ((Ind.yonedaCompInclusion.app B).inv ≫ (Ind.inclusion C).map g ≫ 𝟙 _))
    rw [Functor.map_comp, Category.comp_id, Category.comp_id, ← Category.assoc]
    rfl

/-- A represented object in the Ind category of a locally small category with homs
in `Type 0` is finitely presentable for small filtered colimits. -/
public lemma presentable (B : C) : IsFinitelyPresentable.{0} (Ind.yoneda.obj B) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (evaluationIso B).symm

attribute [local instance] presentable

variable {G : C ⥤ Ind D} (T : Ind C ⥤ Ind D)
  (α : G ⟶ Ind.yoneda ⋙ T) [T.IsLeftKanExtension α]

/-- The unit of a left Kan extension along Ind Yoneda into an Ind category is
invertible by `Functor.LeftExtension.IsPointwiseLeftKanExtension.isIso_hom` and
`IndSheafKanExtensions.hasPointwiseLeftKanExtension_ind_yoneda`. -/
public theorem unit_invertible : IsIso α := by
  have := hasPointwiseLeftKanExtension_ind_yoneda G
  exact (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension T α).isIso_hom

include α in
/-- Any left Kan extension along the Ind Yoneda embedding into an Ind category preserves
the colimit of a small filtered diagram of represented objects. Finality follows
from `Presheaf.final_toCostructuredArrow_comp_pre` after inclusion into presheaves. -/
public theorem preserves_presentation (F : I ⥤ C) : PreservesColimit (F ⋙ Ind.yoneda) T := by
  have := hasPointwiseLeftKanExtension_ind_yoneda G
  have := unit_invertible T α
  constructor
  intro c hc
  let L := c.toCostructuredArrow ⋙ CostructuredArrow.pre F Ind.yoneda c.pt
  have : L.Final := by
    unfold L
    rw [Functor.final_iff_comp_equivalence _
      (CostructuredArrow.post Ind.yoneda (Ind.inclusion C) c.pt),
      Functor.final_iff_comp_equivalence _
        (CostructuredArrow.mapNatIso (Ind.yonedaCompInclusion (C := C))).functor]
    let e : F ⋙ yoneda ≅ (F ⋙ Ind.yoneda) ⋙ Ind.inclusion C :=
      Functor.isoWhiskerLeft F Ind.yonedaCompInclusion.symm
    exact Presheaf.final_toCostructuredArrow_comp_pre F
      ((IsColimit.precomposeHomEquiv e ((Ind.inclusion C).mapCocone c)).symm
        (isColimitOfPreserves (Ind.inclusion C) hc))
  let e : F ⋙ G ≅ (F ⋙ Ind.yoneda) ⋙ T := Functor.isoWhiskerLeft F (asIso α)
  let h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension T α c.pt
  exact ⟨(IsColimit.precomposeHomEquiv e (T.mapCocone c))
    ((Functor.Final.isColimitWhiskerEquiv (F := L) _).symm h)⟩

private def presentationIso (F : I ⥤ C) :
    colimit (F ⋙ G) ≅ T.obj (colimit (F ⋙ Ind.yoneda)) :=
  have := unit_invertible T α
  have := preserves_presentation T α F
  HasColimit.isoOfNatIso (Functor.isoWhiskerLeft F (asIso α)) ≪≫
    (preservesColimitIso T (F ⋙ Ind.yoneda)).symm

private lemma leg_presentationIso (F : I ⥤ C) (i : I) :
    colimit.ι (F ⋙ G) i ≫ (presentationIso T α F).hom =
      α.app (F.obj i) ≫ T.map (colimit.ι (F ⋙ Ind.yoneda) i) := by
  have := unit_invertible T α
  have := preserves_presentation T α F
  unfold presentationIso
  rw [Iso.trans_hom, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom, Iso.symm_hom,
    Category.assoc]
  exact congrArg (fun f => α.app (F.obj i) ≫ f) (ι_preservesColimitIso_inv T (F ⋙ Ind.yoneda) i)

/-- A left Kan extension `T` of `G` along Ind Yoneda, evaluated on filtered Ind colimits,
is naturally isomorphic to forming the colimit after applying `G` at every stage. -/
public def stages (I : Type) [SmallCategory I] [IsFiltered I] :
    (Functor.whiskeringRight I C (Ind D)).obj G ⋙ colim ≅ Ind.lim I ⋙ T := by
  refine NatIso.ofComponents (presentationIso T α) ?_
  intro F H u
  apply colimit.hom_ext
  intro i
  change colimit.ι (F ⋙ G) i ≫ colim.map (Functor.whiskerRight u G) ≫ _ =
    colimit.ι (F ⋙ G) i ≫ (presentationIso T α F).hom ≫
      T.map (colim.map (Functor.whiskerRight u Ind.yoneda))
  rw [← Category.assoc, colimit.ι_map, Category.assoc, leg_presentationIso,
    ← Category.assoc (colimit.ι _ _), leg_presentationIso, Category.assoc, ← T.map_comp,
    colimit.ι_map, T.map_comp]
  exact α.naturality_assoc (u.app i) _

section

variable {E : Type*} [Category.{0} E] [Abelian E] [HasFilteredColimits.{0} E]

private lemma epi_at_stage {A : E} [IsFinitelyPresentable.{0} A] {F : I ⥤ E}
    {c : Cocone F} (hc : IsColimit c) (p : c.pt ⟶ A) [Epi p] :
    ∃ i, Epi (c.ι.app i ≫ p) := by
  let u : F ⟶ (Functor.const I).obj A :=
    { app i := c.ι.app i ≫ p
      naturality i j f := by simp }
  let Q := cokernel u
  let π := cokernel.π u
  let b := (Cocone.precompose π).obj (colimit.cocone Q)
  have : IsConnected I := IsFiltered.isConnected I
  let f : A ⟶ colimit Q := (isColimitConstCocone I A).desc b
  have hf (i : I) : f = π.app i ≫ colimit.ι Q i :=
    (Category.id_comp _).symm.trans ((isColimitConstCocone I A).fac b i)
  have hz : f = 0 := by
    apply (cancel_epi p).mp
    apply hc.hom_ext
    intro i
    rw [comp_zero, comp_zero, hf i, ← Category.assoc, ← Category.assoc]
    have h : (c.ι.app i ≫ p) ≫ π.app i = 0 :=
      NatTrans.congr_app (cokernel.condition u) i
    rw [h, zero_comp]
  obtain ⟨i⟩ := IsFiltered.nonempty (C := I)
  obtain ⟨j, a, _, h⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (X := A) (colimit.isColimit Q)
    (π.app i) (0 : A ⟶ Q.obj i) ((hf i).symm.trans (hz.trans zero_comp.symm))
  have hj : π.app j = 0 :=
    (Category.id_comp (π.app j)).symm.trans ((π.naturality a).trans (h.trans zero_comp))
  have he := (ShortComplex.exact_cokernel u).map ((evaluation I E).obj j)
  exact ⟨j, he.epi_f_iff.mpr hj⟩

end

/-- In an abelian Ind category, every epimorphism onto a represented object admits an
epimorphic refinement by a represented object. -/
public theorem refine_epi [Abelian (Ind C)] {A : C} {V : Ind C}
    (p : V ⟶ Ind.yoneda.obj A) [Epi p] :
    ∃ (B : C) (e : B ⟶ A), Epi e ∧ ∃ s : Ind.yoneda.obj B ⟶ V, s ≫ p = Ind.yoneda.map e := by
  let F := V.presentation.F
  let c := colimit.cocone (F ⋙ Ind.yoneda)
  let l := V.colimitPresentationCompYoneda.hom
  obtain ⟨i, hi⟩ := epi_at_stage (colimit.isColimit (F ⋙ Ind.yoneda)) (l ≫ p)
  let s := c.ι.app i ≫ l
  let e : F.obj i ⟶ A := Ind.yoneda.preimage (s ≫ p)
  have he : Ind.yoneda.map e = s ≫ p := Ind.yoneda.map_preimage _
  refine ⟨F.obj i, e, Ind.yoneda.epi_of_epi_map ?_, s, he.symm⟩
  rw [he]
  unfold s
  rw [Category.assoc]
  exact hi

include α in
/-- If every map from a represented object lifts along `p`, its image under a left
Kan extension along Ind Yoneda into an Ind category is epi. -/
public theorem map_epi_of_lifts {X Y : Ind C} (p : X ⟶ Y)
    (h : ∀ (A : C) (f : Ind.yoneda.obj A ⟶ Y), ∃ s : Ind.yoneda.obj A ⟶ X, s ≫ p = f) :
    Epi (T.map p) := by
  let F := Y.presentation.F
  let e := Y.colimitPresentationCompYoneda
  have := preserves_presentation T α F
  constructor
  intro Z a b hab
  apply (cancel_epi (T.map e.hom)).mp
  apply (isColimitOfPreserves T (colimit.isColimit (F ⋙ Ind.yoneda))).hom_ext
  intro i
  let t := colimit.ι (F ⋙ Ind.yoneda) i
  obtain ⟨s, hs⟩ := h (F.obj i) (t ≫ e.hom)
  change T.map t ≫ _ = T.map t ≫ _
  rw [← Category.assoc, ← Category.assoc, ← T.map_comp, ← hs, T.map_comp,
    Category.assoc, Category.assoc, hab]

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
