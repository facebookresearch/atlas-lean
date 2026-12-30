/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
public import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism

/-!
# Transport on completed fibres at every place

Let `X` be a scheme over an adelic field `A` and `e : L ≅ M` an isomorphism of module sheaves
on `X`. At each place, `allPlaceIso` identifies the completed fibres of `L` and `M` at a point
by a linear equivalence over its completed residue field. If the point lies over an open `U`,
the equivalence sends the value of any section `s` of `L` on `U` to the value of `e.hom.app U s`.

More generally, `localPullbackSection_map` says that pulling a section on `U` back along a
scheme morphism `f` commutes with applying any module-sheaf morphism, on every open
`W ≤ f ⁻¹ᵁ U`.

## References

For the completed fibre of a line bundle, see
[X. Yuan and S.-W. Zhang, *Adelic Line Bundles on Quasi-projective Varieties*
(§3.2.2, p. 72)][yuanZhang2025Adelic].
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.GenericSectionMaps

open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
open _root_.MathlibExt.AlgebraicGeometry.LineBundleTaskContracts (pullbackSection)
open Scheme.Modules (pullback pullbackComp pullbackCongr)

private theorem openSectionsIso_inv_naturality {Z : Scheme.{0}} {L M : Z.Modules} (g : L ⟶ M)
    (U : Z.Opens) (s : Γ(L, U)) :
    ((pullback U.ι).map g).app ⊤ ((openSectionsIso (Over.mk Z.toSpecΓ) L U).inv s) =
      (openSectionsIso (Over.mk Z.toSpecΓ) M U).inv (g.app U s) := by
  let i := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let j := homOfLE (U.ι_image_le (⊤ : U.toScheme.Opens))
  let t : Γ(L.restrict U.ι, ⊤) := L.presheaf.map j.op s
  have hn := congrArg (fun ψ : L.restrict U.ι ⟶ (pullback U.ι).obj M ↦ ψ.app ⊤ t)
    (i.hom.naturality g).symm
  exact hn.trans (congrArg ((i.hom.app M).app ⊤) (NatTrans.naturality_apply g.mapPresheaf j.op s))

private theorem topSectionHom_naturality {Z : Scheme.{0}} {L M : Z.Modules} (g : L ⟶ M)
    (s : Γ(L, ⊤)) : topSectionHom Z L s ≫ g = topSectionHom Z M (g.app ⊤ s) := by
  let A := Over.mk Z.toSpecΓ
  refine (sectionHom_homSection A M _).symm.trans (congrArg (sectionHom A M) ?_)
  exact congrArg (g.app ⊤) (homSection_sectionHom A L s)

private theorem pullbackSection_comp {Y Z : Scheme.{0}} (f : Y ⟶ Z) {L M : Z.Modules}
    (s : structureModule Z ⟶ L) (g : L ⟶ M) :
    pullbackSection f (s ≫ g) = pullbackSection f s ≫ (pullback f).map g := by
  unfold pullbackSection
  rw [(pullback f).map_comp s g]
  exact (Category.assoc (obj := Y.Modules) _ _ _).symm

private abbrev pullbackComparison {Y Z : Scheme.{0}} (f : Y ⟶ Z) (U : Z.Opens) (W : Y.Opens)
    (h : W ≤ f ⁻¹ᵁ U) :=
  pullbackComp (f.resLE U W h) U.ι ≪≫ pullbackCongr (Scheme.Hom.resLE_comp_ι f h) ≪≫
    (pullbackComp W.ι f).symm

private abbrev pulledSection {Y Z : Scheme.{0}} (f : Y ⟶ Z) (N : Z.Modules) (U : Z.Opens)
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(N, U)) :
    structureModule W.toScheme ⟶ (pullback W.ι).obj ((pullback f).obj N) :=
  pullbackSection (f.resLE U W h) (topSectionHom U.toScheme ((pullback U.ι).obj N)
    ((openSectionsIso (Over.mk Z.toSpecΓ) N U).inv s)) ≫ (pullbackComparison f U W h).hom.app N

private theorem pulledSection_naturality {Y Z : Scheme.{0}} (f : Y ⟶ Z) {L M : Z.Modules}
    (g : L ⟶ M) (U : Z.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    pulledSection f L U W h s ≫ (pullback W.ι).map ((pullback f).map g) =
      pulledSection f M U W h (g.app U s) := by
  let a := f.resLE U W h
  let c := pullbackComparison f U W h
  let gU := (pullback U.ι).map g
  have hq := (topSectionHom_naturality gU ((openSectionsIso (Over.mk Z.toSpecΓ) L U).inv s)).trans
    (congrArg (topSectionHom U.toScheme ((pullback U.ι).obj M))
      (openSectionsIso_inv_naturality g U s))
  change (pullbackSection a _ ≫ c.hom.app L) ≫ (pullback f ⋙ pullback W.ι).map g = _
  rw [Category.assoc, ← c.hom.naturality g]
  change pullbackSection a _ ≫ (pullback a).map gU ≫ c.hom.app M = _
  rw [← Category.assoc, ← pullbackSection_comp, hq]

-- Evaluate a commuting square of section morphisms at one, then return to the open of the scheme.
private theorem map_openSection_of_comp {Y : Scheme.{0}} {L M : Y.Modules} (g : L ⟶ M)
    (W : Y.Opens) {s : structureModule W.toScheme ⟶ (pullback W.ι).obj L}
    {t : structureModule W.toScheme ⟶ (pullback W.ι).obj M} (h : s ≫ (pullback W.ι).map g = t) :
    g.app W ((openSectionsIso (Over.mk Y.toSpecΓ) L W).hom
      ((s.val.app (Opposite.op ⊤)).hom (1 : Γ(W.toScheme, ⊤)))) =
    (openSectionsIso (Over.mk Y.toSpecΓ) M W).hom
      ((t.val.app (Opposite.op ⊤)).hom (1 : Γ(W.toScheme, ⊤))) := by
  let I := openSectionsIso (Over.mk Y.toSpecΓ)
  apply (ConcreteCategory.bijective_of_isIso (I M W).inv).1
  refine (openSectionsIso_inv_naturality g W _).symm.trans ?_
  refine (congrArg (((pullback W.ι).map g).app ⊤) ((I L W).hom_inv_id_apply _)).trans ?_
  refine Eq.trans ?_ ((I M W).hom_inv_id_apply _).symm
  exact congrArg (fun u : structureModule W.toScheme ⟶ (pullback W.ι).obj M ↦
    u.app ⊤ (1 : Γ(W.toScheme, ⊤))) h

/-- Pulling back a local section commutes with a module-sheaf morphism on every open
contained in the inverse image of the section's domain. -/
public theorem localPullbackSection_map {Y Z : Scheme.{0}} (f : Y ⟶ Z) {L M : Z.Modules}
    (g : L ⟶ M) (U : Z.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    ((pullback f).map g).app W (localPullbackSection f L U W h s) =
      localPullbackSection f M U W h (g.app U s) := by
  rw [localPullbackSection.eq_1, localPullbackSection.eq_1]
  apply map_openSection_of_comp
  exact pulledSection_naturality f g U W h s

end MathlibExt.AlgebraicGeometry.GenericSectionMaps

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open PlacewiseMetrizedLineModels RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open WantedExt.AlgebraicGeometry.MetrizedLineOperations (lineFibreIso)

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K))) (L M : X.left.Modules)

/-- Every algebraic line isomorphism has its source-normalized completed-fibre map. -/
public def allPlaceIso (e : L ≅ M) : AllPlaceIso (A := A) (X := X) e := by
  let F (v : A.places) := lineFibreIso (A.completion v) (placeScheme A X v) _ _
    ((Scheme.Modules.pullback (placeProjection A X v)).mapIso e)
  refine ⟨fun v ↦ (F v).map, ?_⟩
  intro U s v p hp
  let f := placeProjection A X v
  refine ((F v).section_normalized (f ⁻¹ᵁ U) (placeSection U s v) p hp).trans ?_
  exact congrArg (fun t : Γ(placeLine A X M v, f ⁻¹ᵁ U) ↦
    ValuedLineFibres.evaluateSection (A.completion v) (placeScheme A X v) _ t p hp)
    (GenericSectionMaps.localPullbackSection_map f e.hom U (f ⁻¹ᵁ U) le_rfl s)

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
