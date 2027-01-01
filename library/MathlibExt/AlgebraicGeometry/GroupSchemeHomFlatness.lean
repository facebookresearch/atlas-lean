/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The comparison of stalks with localized affine charts adapts the corresponding step of
`Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` (Mathlib).
Copyright (c) 2024 Christian Merten. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Author: Christian Merten.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupSchemes
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates
import MathlibExt.AlgebraicGeometry.Sections
import MathlibExt.RingTheory.Flat.OpenFlatLocus

/-!
# Flatness of homomorphisms of group schemes

The stalkwise flat locus is open on Noetherian charts. Over an algebraically closed field,
translations carry any rational point to any other while preserving that locus.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open WantedExt.AlgebraicGeometry.GroupSchemes

namespace AlgebraicGeometry

universe u

private theorem flatAt_iff_chart {X Y : Scheme.{u}} {f : X ⟶ Y}
    (U : Y.Opens) (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) {x : V} :
    letI _alg := (f.appLE U V e).hom.toAlgebra
    (f.stalkMap x.val).hom.Flat ↔
      Module.Flat Γ(Y, U) (Localization.AtPrime (hV.primeIdealOf x).asIdeal) := by
  let alg := (f.appLE U V e).hom.toAlgebra
  let p := (hU.primeIdealOf ⟨f x.val, e x.property⟩).asIdeal
  let q := (hV.primeIdealOf x).asIdeal
  have hpq : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV e x.property).1).symm⟩
  let localAlg := Localization.AtPrime.algebraOfLiesOver p q
  exact (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV e x.property)).trans
    (RingHom.flat_algebraMap_iff.trans (Module.flat_iff_of_isLocalization
      (Localization.AtPrime p) p.primeCompl (Localization.AtPrime q)))

private theorem isOpen_flatAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] : IsOpen {x | (f.stalkMap x).hom.Flat} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, e⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  let alg := (f.appLE U V e).hom.toAlgebra
  have hft : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have hnoeth : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let W := {q : PrimeSpectrum Γ(X, V) | Module.Flat Γ(Y, U) (Localization.AtPrime q.asIdeal)}
  have hopen : IsOpen W := Module.Flat.isOpen_setOf_flat_localization_atPrime
  refine ⟨Subtype.val '' (hV.primeIdealOf ⁻¹' W), ?_, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (flatAt_iff_chart (f := f) U hU hV e (x := z)).mpr hz
  · exact V.isOpenEmbedding'.isOpenMap _ (hopen.preimage hV.isoSpec.hom.continuous)
  · exact ⟨⟨x, hxV⟩, (flatAt_iff_chart (f := f) U hU hV e (x := ⟨x, hxV⟩)).mp hx, rfl⟩

private def leftTranslation {S : Scheme.{u}} {G : Grp (Over S)} (a : 𝟙_ _ ⟶ G.X) :
    G.X ≅ G.X := (λ_ G.X).symm ≪≫ GrpObj.shearIso a ≪≫ λ_ G.X

private theorem leftTranslation_hom {S : Scheme.{u}} {G : Grp (Over S)} (a : 𝟙_ _ ⟶ G.X) :
    (leftTranslation a).hom = (toUnit G.X ≫ a) * 𝟙 G.X := by
  simp [leftTranslation, leftUnitor_hom, Hom.mul_def, comp_lift_assoc]

private theorem flatAt_precomp {X Y Z : Scheme.{u}} {i : X ⟶ Y} [IsOpenImmersion i]
    {f : Y ⟶ Z} {x : X} : ((i ≫ f).stalkMap x).hom.Flat ↔ (f.stalkMap (i x)).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.Flat.respectsIso.cancel_right_isIso _ _

private theorem flatAt_postcomp {X Y Z : Scheme.{u}} {f : X ⟶ Y} (i : Y ⟶ Z)
    [IsOpenImmersion i] {x : X} : ((f ≫ i).stalkMap x).hom.Flat ↔ (f.stalkMap x).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.Flat.respectsIso.cancel_left_isIso _ _

private theorem flatAt_translate {S : Scheme.{u}} {G H : Grp (Over S)} (f : G.X ⟶ H.X)
    [IsMonHom f] (a : 𝟙_ _ ⟶ G.X) (x : G.X.left) (hx : (f.left.stalkMap x).hom.Flat) :
    (f.left.stalkMap ((leftTranslation a).hom.left x)).hom.Flat := by
  let b := a ≫ f
  have square : (leftTranslation a).hom ≫ f = f ≫ (leftTranslation b).hom := by
    simp [leftTranslation_hom, MonObj.mul_comp, MonObj.comp_mul, b]
  have comm := congrArg (fun h : G.X ⟶ H.X ↦ h.left) square
  apply (flatAt_precomp (i := (leftTranslation a).hom.left) (f := f.left) (x := x)).mp
  rw [show (leftTranslation a).hom.left ≫ f.left = f.left ≫ (leftTranslation b).hom.left from comm]
  exact (flatAt_postcomp (leftTranslation b).hom.left).mpr hx

private theorem flat_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {G H : Grp (Over (Spec (.of k)))} (f : G.X ⟶ H.X) [IsMonHom f]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (hne : ∃ x, (f.left.stalkMap x).hom.Flat) : Flat f.left := by
  have hcomp : LocallyOfFiniteType (f.left ≫ H.X.hom) := f.w.symm ▸ ‹LocallyOfFiniteType G.X.hom›
  have hft := locallyOfFiniteType_of_comp f.left H.X.hom
  have hnoeth := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  have hjac := LocallyOfFiniteType.jacobsonSpace G.X.hom
  let U : G.X.left.Opens := ⟨_, isOpen_flatAt f.left⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsU⟩ :=
    (dense_setOf_exists_section_of_isAlgClosed G.X.hom).exists_mem_open U.isOpen hne
  let g₀ : 𝟙_ _ ⟶ G.X := Over.homMk s hs
  have allRat (g : 𝟙_ _ ⟶ G.X) : g.left (IsLocalRing.closedPoint k) ∈ U := by
    let a := g * g₀⁻¹
    have move : g₀ ≫ (leftTranslation a).hom = g := by
      simp [leftTranslation_hom, MonObj.comp_mul, a]
    have eval := congrArg (fun h : 𝟙_ _ ⟶ G.X ↦ h.left (IsLocalRing.closedPoint k)) move
    rw [← eval]
    exact flatAt_translate f a _ hsU
  apply Flat.of_stalkMap
  intro x
  by_contra hx
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (show (U : Set G.X.left)ᶜ.Nonempty from
    ⟨x, hx⟩) U.isOpen.isClosed_compl.isLocallyClosed
  let g : 𝟙_ _ ⟶ G.X := Over.homMk (pointOfClosedPoint G.X.hom z hzc)
    (pointOfClosedPoint_comp G.X.hom z hzc)
  exact hz ((pointOfClosedPoint_apply G.X.hom z hzc (IsLocalRing.closedPoint k)) ▸ allRat g)

private theorem flatAt_pullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {p : X' ⟶ X} {q : Y' ⟶ Y} (square : IsPullback p g f q)
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] (x : X')
    (hx : (f.stalkMap (p x)).hom.Flat) : (g.stalkMap x).hom.Flat := by
  let U : X.Opens := ⟨_, isOpen_flatAt f⟩
  have hU : Flat (U.ι ≫ f) := Flat.of_stalkMap _ fun z ↦
    (flatAt_precomp (i := U.ι) (f := f) (x := z)).mpr z.property
  let V := p ⁻¹ᵁ U
  have hV : Flat (V.ι ≫ g) := MorphismProperty.of_isPullback
    (P := @Flat) ((isPullback_morphismRestrict p U).paste_vert square) hU
  let z : V := ⟨x, hx⟩
  exact (flatAt_precomp (i := V.ι) (f := g) (x := z)).mp (Flat.stalkMap (V.ι ≫ g) z)

private theorem flatDescends : MorphismProperty.DescendsAlong (@Flat : MorphismProperty Scheme.{u})
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply HasRingHomProperty.descendsAlong_flat
  apply RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso
  intro R B A _ _ _ _ _ hfaith hflat
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hfaith
  rw [RingHom.flat_algebraMap_iff] at hflat ⊢
  exact Module.Flat.of_flat_tensorProduct R A B

/-- **Flatness at one point of a group-scheme homomorphism.** Let $G$ and $H$ be group schemes
of finite type over a field $k$. If the local ring map of a homomorphism $f : G \to H$ is flat
at some point of $G$, not necessarily a closed point, then $f$ is flat everywhere.

Source: [J.-E. Bertin, *Généralités sur les schémas en groupes* (Exposé VI B, §1.1 and
Proposition 1.3, (i) ⇒ (ii), pp. 333–334)][bertin2011sga3vib] (not read; unverified). -/
public theorem flat_of_exists_flat_stalkMap_of_groupHom {k : Type u} [Field k]
    {G H : Grp (Over (Spec (.of k)))} (hG : isFiniteTypeOverField k G)
    (hH : isFiniteTypeOverField k H) (f : G.X ⟶ H.X) (hf : preservesMultiplication G H f)
    (hx : ∃ x, (f.left.stalkMap x).hom.Flat) : Flat f.left := by
  have hGft := hG.1
  have hHft := hH.1
  have hmon := ((groupSchemeCharacterization _).2 G H f).mpr hf
  let K := AlgebraicClosure k
  let π := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := Over.pullback π
  let G' := F.mapGrp.obj G
  let H' := F.mapGrp.obj H
  let f' : G'.X ⟶ H'.X := F.map f
  let p := pullback.fst G.X.hom π
  let q := pullback.fst H.X.hom π
  have sq : IsPullback p f'.left f.left q := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback H.X.hom π)
    · simpa [p, f', F, f.w] using IsPullback.of_hasPullback G.X.hom π
    · exact (pullback.lift_fst _ _ _).symm
  have hcomp : LocallyOfFiniteType (f.left ≫ H.X.hom) := f.w.symm ▸ hGft
  have hft := locallyOfFiniteType_of_comp f.left H.X.hom
  have hnoeth := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
  obtain ⟨x, hflat⟩ := hx
  obtain ⟨z, hz⟩ := p.surjective x
  have hG' : LocallyOfFiniteType G'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom π))
  have hH' : LocallyOfFiniteType H'.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom π))
  have hmon' : IsMonHom f' := by
    let bundled : G ⟶ H := Grp.homMk f
    exact (F.mapGrp.map bundled).hom.isMonHom_hom
  have hup := flat_of_isAlgClosed (G := G') (H := H') f' ⟨z, flatAt_pullback sq z (hz ▸ hflat)⟩
  have hdesc := flatDescends.{u}
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Flat) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq.flip
    ⟨⟨inferInstanceAs (Surjective (pullback.fst H.X.hom π)),
      inferInstanceAs (Flat (pullback.fst H.X.hom π))⟩,
      inferInstanceAs (QuasiCompact (pullback.fst H.X.hom π))⟩ hup

end AlgebraicGeometry
