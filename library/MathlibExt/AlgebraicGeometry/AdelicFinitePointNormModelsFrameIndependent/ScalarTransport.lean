/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations

/-!
# Scalar transport on the metrized line over a field point

A ground-field unit acts simultaneously on the algebraic line and on all its completed fibres.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GenericSectionMaps LineBundleTaskContracts SchemeModuleLinear MeasuredLinePointHeights
open PlacewiseMetrizedLineModels AdelicCompletionEvaluations AdelicCompletionOperations

private abbrev sectionArrow {Y : Scheme.{0}} (L : Y.Modules) (U : Y.Opens) (s : Γ(L, U)) :=
  topSectionHom U.toScheme _ ((openSectionsIso (Over.mk Y.toSpecΓ) L U).inv s)

private theorem sectionArrow_map {Y : Scheme.{0}} {L M : Y.Modules} (g : L ⟶ M) (U : Y.Opens)
    (s : Γ(L, U)) : sectionArrow M U (g.app U s) =
      sectionArrow L U s ≫ (Scheme.Modules.pullback U.ι).map g := by
  let H := Over.mk U.toScheme.toSpecΓ
  apply (Function.LeftInverse.injective (sectionHom_homSection H _))
  change homSection H (sectionArrow M U (g.app U s)) =
    ((Scheme.Modules.pullback U.ι).map g).app ⊤ (homSection H (sectionArrow L U s))
  change homSection H (sectionHom H _ _) =
    ((Scheme.Modules.pullback U.ι).map g).app ⊤ (homSection H (sectionHom H _ _))
  refine (homSection_sectionHom H _ _).trans (Eq.trans ?_
    (congrArg (((Scheme.Modules.pullback U.ι).map g).app ⊤) (homSection_sectionHom H _ _).symm))
  let j := (homOfLE (U.ι_image_le ⊤)).op
  let E := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom
  exact (congrArg ((E.app M).app ⊤) (NatTrans.naturality_apply g.mapPresheaf j s).symm).trans
    (congrArg (fun k ↦ k.app ⊤ (L.presheaf.map j s)) (E.naturality g))

private theorem sectionArrow_pull {Y Z : Scheme.{0}} (f : Z ⟶ Y) (L : Y.Modules)
    (U : Y.Opens) (W : Z.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    sectionArrow _ W (localPullbackSection f L U W h s) =
      pullbackSection (f.resLE U W h) (sectionArrow L U s) ≫
        (Scheme.Modules.pullbackComp (f.resLE U W h) U.ι).hom.app L ≫
        (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).hom.app L ≫
        (Scheme.Modules.pullbackComp W.ι f).inv.app L := by
  let I := openSectionsIso (Over.mk Z.toSpecΓ) ((Scheme.Modules.pullback f).obj L) W
  exact (congrArg (topSectionHom W.toScheme _) (I.hom_inv_id_apply _)).trans
    (sectionHom_homSection (Over.mk W.toScheme.toSpecΓ) _ _)

private theorem localPullback_map {Y Z : Scheme.{0}} (f : Z ⟶ Y) {L M : Y.Modules} (g : L ⟶ M)
    (U : Y.Opens) (W : Z.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    ((Scheme.Modules.pullback f).map g).app W (localPullbackSection f L U W h s) =
      localPullbackSection f M U W h (g.app U s) := by
  let I := openSectionsIso (Over.mk Z.toSpecΓ) ((Scheme.Modules.pullback f).obj M) W
  apply (ConcreteCategory.bijective_of_isIso I.inv).1
  apply (Function.LeftInverse.injective (homSection_sectionHom (Over.mk W.toScheme.toSpecΓ) _))
  change sectionArrow _ W _ = sectionArrow _ W _
  rw [sectionArrow_map, sectionArrow_pull, sectionArrow_pull, sectionArrow_map]
  let a := f.resLE U W h
  let C := Scheme.Modules.pullbackComp a U.ι ≪≫
    Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f h) ≪≫
    (Scheme.Modules.pullbackComp W.ι f).symm
  let e := CoherentCurveLinearSeries.pullbackStructureModuleIso a
  let B := Scheme.Modules.pullback a
  let q := sectionArrow L U s
  change ((e.inv ≫ B.map q) ≫ C.hom.app L) ≫ _ =
    (e.inv ≫ B.map (q ≫ (Scheme.Modules.pullback U.ι).map g)) ≫ C.hom.app M
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun k ↦ e.inv ≫ B.map q ≫ k) (C.hom.naturality g).symm

-- An isomorphism to the spectrum of the valued ground field determines both the
-- underlying point and its absolute value.
private theorem point_unique {k : Type} [NormedField k] (Y : Over (Spec (.of k))) [IsIso Y.hom]
    (p q : ValuedLineFibres.Point k Y) : p = q := by
  obtain ⟨x, v, hv⟩ := p
  obtain ⟨y, w, hw⟩ := q
  have hxy : x = y := (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map Y.hom)).1
    (Subsingleton.elim (Y.hom x) (Y.hom y))
  subst y
  congr 1
  apply DFunLike.ext
  intro r
  let e := (Scheme.Spec.residueFieldIsoOfField (Y.hom x)).symm ≪≫ asIso (Y.hom.residueFieldMap x)
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 r
  have he : BerkovichAnalytification.scalarMap k Y x t = r :=
    (congrArg (fun f : CommRingCat.of k ⟶ Y.left.residueField x ↦ f t)
      (Y.hom.residueFieldIsoOfField_inv_residueFieldMap x).symm).trans ht
  exact he ▸ (hv t).trans (hw t).symm

variable {K : Type} [Field K] {A : AdelicField K}

/-- **Unique valued point above a ground-field place.** The base change of $\operatorname{Spec} K$
by a place $v$ is the spectrum of the completed ground field, whose only valued point carries
its given norm.

Source: local derivation from residue-field functoriality; for the setting see
[Yuan–Zhang, *Adelic line bundles on quasi-projective varieties* (§3.4)][yuanZhangAdelicV9]. -/
public theorem basePoint_unique (v : A.places) (p q : Point (X := BasePoint (K := K)) v) :
    p = q := by
  let isoBase : IsIso (placeScheme A (BasePoint (K := K)) v).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (.of K)))
      (Spec.map (CommRingCat.ofHom (A.embedding v)))))
  exact point_unique _ p q


private abbrev baseEnd (a : K) (L : (Spec (.of K)).Modules) : L ⟶ L :=
  (baseRingToCenter K (BasePoint (K := K)) a).app L

private theorem scalar_apply_top (a : K) (L : (Spec (.of K)).Modules)
    (z : Sections (BasePoint (K := K)) L) : (baseEnd a L).app ⊤ z = a • z := by
  let Y := BasePoint (K := K)
  let r : Γ(Spec (.of K), ⊤) := GenericSectionMaps.scalarMap Y a
  let z' : Γ(L, ⊤) := z
  have hr : (Spec (.of K)).presheaf.map (homOfLE (le_refl ⊤)).op r = r :=
    congrArg (fun f : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) ↦ f r)
      ((Spec (.of K)).presheaf.map_id (op ⊤))
  exact congrArg (fun t : Γ(Spec (.of K), ⊤) ↦ t • z') hr

private theorem pointSection_baseEnd (a : K) (L : (Spec (.of K)).Modules)
    (U : (Spec (.of K)).Opens) (s : Γ(L, U)) (hx : IsLocalRing.closedPoint K ∈ U) :
    let X := BasePoint (K := K)
    pointSection X L (𝟙 X) U ((baseEnd a L).app U s) hx =
      a • pointSection X L (𝟙 X) U s hx := by
  let X := BasePoint (K := K)
  let f := 𝟙 (Spec (.of K))
  let Q := (Scheme.Modules.pullback f).obj L
  let I := (Scheme.Modules.pullbackId (Spec (.of K))).app L
  let z := pointSection X L (𝟙 X) U s hx
  refine (localPullback_map f (baseEnd a L) U ⊤ _ s).symm.trans ?_
  change ((Scheme.Modules.pullback f).map (baseEnd a L)).app ⊤ z = a • z
  rw [← scalar_apply_top a Q]
  apply (ConcreteCategory.bijective_of_isIso (I.hom.app ⊤)).1
  exact congrArg (fun t : Q ⟶ L ↦ t.app ⊤ z)
    (((Scheme.Modules.pullbackId (Spec (.of K))).hom.naturality (baseEnd a L)).trans
      ((baseRingToCenter K X a).naturality I.hom))

private local instance residueAlgebra {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    (p : ValuedLineFibres.Point k Y) :
    Algebra (Y.left.presheaf.stalk p.schemePoint) (ValuedLineFibres.CompletedResidue k Y p) :=
  ValuedLineFibres.completedLocalAlgebra k Y p

private local instance completedFibreModule {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {L : Y.left.Modules} (p : ValuedLineFibres.Point k Y) :
    Module (ValuedLineFibres.CompletedResidue k Y p) (ValuedLineFibres.Fibre k Y L p) :=
  TensorProduct.leftModule (R := Y.left.presheaf.stalk p.schemePoint)
    (M := ValuedLineFibres.CompletedResidue k Y p) (N := ValuedLineFibres.moduleStalk k Y L p)

private def scaleEquiv {k : Type} [NormedField k] (Y : Over (Spec (.of k))) (L : Y.left.Modules)
    (p : ValuedLineFibres.Point k Y) (a : (ValuedLineFibres.CompletedResidue k Y p)ˣ) :
    ValuedLineFibres.Fibre k Y L p ≃ₗ[ValuedLineFibres.CompletedResidue k Y p]
      ValuedLineFibres.Fibre k Y L p :=
  LinearEquiv.smulOfUnit a

private theorem scale_semilinear {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {L : Y.left.Modules} (p : ValuedLineFibres.Point k Y) {R V : Type} [Field R]
    [AddCommGroup V] [Module R V] (σ : R →+* ValuedLineFibres.CompletedResidue k Y p)
    (f : V →ₛₗ[σ] ValuedLineFibres.Fibre k Y L p) (a : Rˣ) (z : V) :
    scaleEquiv Y L p (Units.map σ.toMonoidHom a) (f z) = f ((a : R) • z) :=
  (f.map_smulₛₗ (a : R) z).symm

/-- **A ground-field unit acts on every completed fibre.** Given a normalized point frame of a
line over $\operatorname{Spec} K$, multiplication by $a\in K^\times$ gives an algebraic
line automorphism acting at every place by the image of $a$ in the completed residue field.

Source: local derivation from the scalar action on sheaves and normalization on sections;
for metrized lines see [Yuan–Zhang, *Adelic line bundles on quasi-projective varieties*
(§3.4)][yuanZhangAdelicV9]. -/
public theorem exists_scalar_transport {L : (Spec (.of K)).Modules}
    (F : PointFrame A BasePoint L (𝟙 BasePoint)) (a : Kˣ) :
    ∃ (e : L ≅ L) (H : AllPlaceIso (A := A) (X := BasePoint) e), ∀ v z,
      H.map v (F.point v) (F.vector v z) = F.vector v ((a : K) • z) := by
  let X := BasePoint (K := K)
  let u := Units.map (baseRingToCenter K X).toMonoidHom a
  let e : L ≅ L := ((Aut.unitsEndEquivAut _ u).asIso).app L
  have he : e.hom = baseEnd (a : K) L := rfl
  let scale (v : A.places) (p : Point (X := X) v) :=
    Units.map (completedScalars A X v p).toMonoidHom a
  have onVector (v : A.places) (z : AlgebraicFibre X L (𝟙 X)) :
      scaleEquiv _ _ (F.point v) (scale v (F.point v)) (F.vector v z) =
        F.vector v ((a : K) • z) := by
    exact scale_semilinear (L := placeLine A X L v) (F.point v) _ (F.vector v) a z
  refine ⟨e, ⟨fun v p ↦ scaleEquiv _ _ p (scale v p), ?_⟩, onVector⟩
  intro U s v p hp
  obtain rfl : p = F.point v := basePoint_unique v p _
  have hx : IsLocalRing.closedPoint K ∈ U :=
    (congrArg (· ∈ U) (F.scheme_normalized v)).mp hp
  rw [he, ← F.section_normalized U s hx, ← F.section_normalized U _ hx,
    pointSection_baseEnd]
  exact onVector v _

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
