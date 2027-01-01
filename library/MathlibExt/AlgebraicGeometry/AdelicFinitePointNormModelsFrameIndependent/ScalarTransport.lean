/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
import MathlibExt.AlgebraicGeometry.PullbackLocalFibre
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations

/-!
# Scalar transport on the metrized line over a field point

A ground-field unit acts simultaneously on the algebraic line and on all its completed fibres.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GenericSectionMaps SchemeModuleLinear MeasuredLinePointHeights
open PlacewiseMetrizedLineModels AdelicCompletionEvaluations AdelicCompletionOperations
open MarkedHomEvaluationDifferentials (pb_eq)

private theorem localPullback_map {Y Z : Scheme.{0}} (f : Z ⟶ Y) {L M : Y.Modules} (g : L ⟶ M)
    (U : Y.Opens) (W : Z.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    ((Scheme.Modules.pullback f).map g).app W (localPullbackSection f L U W h s) =
      localPullbackSection f M U W h (g.app U s) := by
  rw [pb_eq, pb_eq]
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  refine (NatTrans.naturality_apply ((Scheme.Modules.pullback f).map g).mapPresheaf
    (homOfLE h).op ((η.app L).app U s)).trans ?_
  exact congrArg (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op)
    (congrArg (fun u ↦ Scheme.Modules.Hom.app u U s) (η.naturality g).symm)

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
