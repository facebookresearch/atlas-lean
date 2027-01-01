/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Yoneda
import Mathlib.CategoryTheory.Sites.Limits

/-!
# Limits of schemes affine over a terminal stage

A small diagram of schemes has a limit if the maps to its terminal stage are affine.
Over each affine chart of that stage, the spectrum of the colimit of the coordinate rings
represents an open subfunctor of the sheaf of cones. These charts glue to give the limit.

## References

* [The Stacks Project Authors, *The Stacks Project*
  (Tag 01YX)][stacks-project] (not read; unverified).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

universe v u

variable {I : Type v} [SmallCategory I] (D : I ⥤ Scheme.{max v u})

private def coneLeg (i : I) : D.cones ⟶ yoneda.obj (D.obj i) where
  app _ := ↾fun a ↦ a.app i

private def presheafCone : Cone (D ⋙ yoneda) where
  pt := D.cones
  π.app := coneLeg D
  π.naturality i j f := by
    ext W a
    exact (show Cone D from ⟨W.unop, a⟩).w f |>.symm

private def presheafConeLimit : IsLimit (presheafCone D) :=
  evaluationJointlyReflectsLimits _ fun W ↦ by
    apply Classical.choice
    apply (Types.isLimit_iff_bijective_sectionOfCone _).mpr
    exact (compCoyonedaSectionsEquiv D W.unop).symm.bijective

private theorem conesSheaf : Presheaf.IsSheaf zariskiTopology D.cones :=
  Sheaf.isSheaf_of_isLimit (D ⋙ zariskiTopology.yoneda) (presheafCone D) (presheafConeLimit D)

variable {o : I} (ho : IsTerminal o) {U : Scheme.{max v u}} (j : U ⟶ D.obj o)

private abbrev toStage (i : I) := D.map (ho.from i)

private def chartDiagram : I ⥤ Scheme.{max v u} :=
  D.toOver (D.obj o) (toStage D ho) (fun f ↦ (coconeOfDiagramTerminal ho D).w f) ⋙
    Over.pullback j ⋙ Over.forget U

private def chartInclusion : chartDiagram D ho j ⟶ D where
  app _ := pullback.fst _ _
  naturality _ _ _ := pullback.lift_fst ..

private abbrev forgetChart := (cones I Scheme).map (chartInclusion D ho j)

private abbrev chartLeg := coneLeg (chartDiagram D ho j) o ≫ yoneda.map (pullback.snd _ j)

private def liftChart {W : Scheme.{max v u}} (a : (Functor.const I).obj W ⟶ D) (b : W ⟶ U)
    (h : a.app o = b ≫ j) : (Functor.const I).obj W ⟶ chartDiagram D ho j where
  app i := pullback.lift (f := toStage D ho i) (g := j) (a.app i) b
    (((⟨W, a⟩ : Cone D).w (ho.from i)).trans h)
  naturality i i' f := by
    apply pullback.hom_ext
    · simpa [chartDiagram, Functor.toOver, Functor.toCostructuredArrow, Over.pullback] using
        ((⟨W, a⟩ : Cone D).w f).symm
    · simp [chartDiagram, Functor.toOver, Functor.toCostructuredArrow, Over.pullback]

private theorem chartSquare [Mono j] :
    IsPullback (forgetChart D ho j) (chartLeg D ho j) (coneLeg D o) (yoneda.map j) := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨W⟩
  apply (Types.isPullback_iff _ _ _ _).mpr
  constructor
  · ext a
    let p : W ⟶ pullback (toStage D ho o) j := a.app o
    change p ≫ pullback.fst _ j = (p ≫ pullback.snd _ j) ≫ j
    rw [Category.assoc, ← pullback.condition]
    simp [toStage]
  constructor
  · intro a b h
    apply NatTrans.ext
    funext i
    exact (cancel_mono (pullback.fst (toStage D ho i) j)).mp
      (congrArg (fun l : (Functor.const I).obj W ⟶ D ↦ l.app i) h.1)
  · intro a b h
    refine ⟨liftChart D ho j a b h, NatTrans.ext (funext fun i ↦ pullback.lift_fst ..), ?_⟩
    exact pullback.lift_snd (a.app o) b _

private theorem affineDiagramLimit (F : I ⥤ Scheme.{max v u}) [∀ i, IsAffine (F.obj i)] :
    HasLimit F := by
  have ringLimits : HasLimitsOfSize.{v, v} (CommRingCat.{max v u})ᵒᵖ :=
    hasLimitsOfSizeShrink.{v, v, u, u} _
  have h (i : I) : Scheme.Spec.essImage (F.obj i) := essImage_Spec.mpr inferInstance
  exact hasLimit_of_iso (Functor.essImage.liftFunctorCompIso F Scheme.Spec h)

private theorem chartRepresentable [IsAffine U] (ha : ∀ i, IsAffineHom (toStage D ho i)) :
    (chartDiagram D ho j).cones.IsRepresentable := by
  have affineChart (i : I) : IsAffine ((chartDiagram D ho j).obj i) := by
    have affineMap : IsAffineHom (toStage D ho i) := ha i
    exact inferInstanceAs (IsAffine (pullback (toStage D ho i) j))
  have chartLimit := affineDiagramLimit (chartDiagram D ho j)
  exact (limit.isLimit (chartDiagram D ho j)).representableBy.isRepresentable

-- This local-surjectivity argument generalizes the one for the Frobenius tower in
-- `MathlibExt.AlgebraicGeometry.NativeGlobalFpPerfection`.
private theorem coverCones {S : Scheme.{u}} (𝒰 : S.OpenCover) {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (p : F ⟶ yoneda.obj S) {pieces : 𝒰.I₀ → Scheme.{u}} (g : ∀ i, yoneda.obj (pieces i) ⟶ F)
    (q : ∀ i, yoneda.obj (pieces i) ⟶ yoneda.obj (𝒰.X i))
    (sq : ∀ i, IsPullback (g i) (q i) p (yoneda.map (𝒰.f i))) :
    Presheaf.IsLocallySurjective zariskiTopology (Sigma.desc g) where
  imageSieve_mem {W} a := by
    apply zariskiTopology.superset_covering _ (zariskiTopology.pullback_stable
      (p.app (op W) a) 𝒰.mem_grothendieckTopology)
    rintro V f ⟨_, b, _, ⟨i⟩, hb⟩
    have h : p.app (op V) (F.map f.op a) = (yoneda.map (𝒰.f i)).app (op V) b :=
      (p.naturality_apply f.op a).trans hb.symm
    obtain ⟨v, hv, -⟩ := Types.exists_of_isPullback ((sq i).app (op V)) _ _ h
    refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (pieces i)) i).app (op V) v, ?_⟩
    exact (congrArg (fun m : yoneda.obj (pieces i) ⟶ F ↦ m.app (op V) v)
      (Sigma.ι_comp_desc g i)).trans hv

/-- A small diagram of schemes has a limit if all the maps to its terminal stage are affine. -/
public theorem hasLimit_of_affine_to_terminal (ha : ∀ i, IsAffineHom (D.map (ho.from i))) :
    HasLimit D := by
  let 𝒰 := (D.obj o).affineCover
  let P (i : 𝒰.I₀) := (chartDiagram D ho (𝒰.f i)).cones
  have chartRep (i : 𝒰.I₀) : (P i).IsRepresentable :=
    chartRepresentable D ho (𝒰.f i) ha
  let g (i : 𝒰.I₀) := (P i).reprW.hom ≫ forgetChart D ho (𝒰.f i)
  let q (i : 𝒰.I₀) := (P i).reprW.hom ≫ chartLeg D ho (𝒰.f i)
  have sq (i : 𝒰.I₀) : IsPullback (g i) (q i) (coneLeg D o) (yoneda.map (𝒰.f i)) :=
    (chartSquare D ho (𝒰.f i)).of_iso' (P i).reprW (.refl _) (.refl _) (.refl _)
      (Category.comp_id _).symm (Category.comp_id _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm) (by simp)
  have cover := coverCones 𝒰 (coneLeg D o) g q sq
  have openCharts (i : 𝒰.I₀) : IsOpenImmersion.presheaf (g i) := by
    have stable :=
      MorphismProperty.relative_isStableUnderBaseChange (@IsOpenImmersion) (F := yoneda)
    exact MorphismProperty.of_isPullback (sq i).flip (MorphismProperty.relative_map (𝒰.map_prop i))
  have globalRep : D.cones.IsRepresentable := LocalRepresentability.isRepresentable
    (F := ⟨_, conesSheaf D⟩) (f := g) openCharts
  exact HasLimit.mk ⟨_, IsLimit.ofRepresentableBy D.cones.representableBy⟩

end AlgebraicGeometry.Scheme
