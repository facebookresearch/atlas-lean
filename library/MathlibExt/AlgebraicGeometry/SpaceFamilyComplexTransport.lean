/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceFamilyChartComparison
import MathlibExt.AlgebraicGeometry.SpaceFamilyCartesianCharts
import MathlibExt.AlgebraicGeometry.ProperCoefficientFunctorMaps
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Inverse images of complexes in proper flat families of algebraic spaces
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry AlgebraicSpaceComplexSourceSites ProperSpaceComplexFamilies
open ClassicalComplexesSourceModels SpaceComplexAffinePresentations

universe u
namespace MathlibExt.AlgebraicGeometry.SpaceFamily

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
  (P : PullbackSystem.{u}) (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A) (R : ChartRestrictionSystem O)
  {D : ProperSpaceSituation.{u}} {T T' : FamilyTest D} (h : T ⟶ T')
  (E : Derived (familySpace D T'))

omit [SourceTheory.{u}] in
private theorem affine_square (V : RelativeAffineChart T') {A B : CommRingCat.{u}}
    (a : V.A ⟶ A) (b : V.B ⟶ B) (c : A ⟶ B) (s : IsPushout V.coefficient a b c) :
    IsPullback (Spec.map b ≫ eqToHom V.scheme_eq.symm) (Spec.map c)
      (chartStructuralMap (familyProjection D T') V.chart) (Spec.map a ≫ V.baseOpen) := by
  have := V.base_openImmersion
  have p := isPullback_SpecMap_of_isPushout _ _ _ _ s
  have q : IsPullback (Spec.map b) (Spec.map c) (Spec.map V.coefficient ≫ V.baseOpen)
      (Spec.map a ≫ V.baseOpen) := IsPullback.of_isLimit
    (PullbackCone.isLimitOfCompMono _ _ V.baseOpen _ p.isLimit)
  refine q.of_iso (Iso.refl _) (eqToIso V.scheme_eq.symm) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) ?_ (by simp)
  simp [V.square]

omit [SourceTheory.{u}] in
private theorem flat_refinement (V : RelativeAffineChart T') {A C : CommRingCat.{u}}
    (l : Spec A ⟶ T.scheme) [IsOpenImmersion l] (a : V.A ⟶ A)
    (ha : Spec.map a ≫ V.baseOpen = l ≫ h.schemeMap)
    (u : represented.obj (Spec C) ⟶ (familySpace D T).sheaf) (hu : IsRepresentablyEtale u)
    (β : A ⟶ C) (f : V.B ⟶ C)
    (hβ : u ≫ familyProjection D T = represented.map (Spec.map β ≫ l))
    (hf : u ≫ sheafMap (familyMap h) = represented.map (Spec.map f ≫ eqToHom V.scheme_eq.symm) ≫
      V.chart.map) : RingHom.Flat β.hom ∧ FlatRefinement V.coefficient β f := by
  let T₀ : FamilyTest D := ⟨Spec A, represented.map l ≫ T.map⟩
  let g : T₀ ⟶ T := ⟨l, rfl⟩
  let b := pushout.inl V.coefficient a
  let c := pushout.inr V.coefficient a
  have p := IsPushout.of_hasPushout V.coefficient a
  have sq := affine_square V a b c p
  rw [ha] at sq
  obtain ⟨v, hv, vp, vh⟩ := from_square (g ≫ h) V.chart _ _ sq
  let W : EtaleChart (familySpace D T₀) := ⟨_, v, hv⟩
  let W' : EtaleChart (familySpace D T) := ⟨_, v ≫ sheafMap (familyMap g),
    chart_forward g (inferInstanceAs (Etale l)) W⟩
  have w : Spec.map f ≫ Spec.map V.coefficient = Spec.map β ≫ Spec.map a := by
    have he := congrArg (fun k => k ≫ familyProjection D T') hf
    have hh := (familySquare h).w
    simp only [Category.assoc, ← hh, ← chartStructuralMap_normalized, V.square] at he
    rw [← Category.assoc, hβ, ← Functor.map_comp, ← Functor.map_comp] at he
    have := V.base_openImmersion
    apply (cancel_mono V.baseOpen).mp
    simpa only [Category.assoc, ha, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      using (represented.map_injective he).symm
  obtain ⟨d, hd, hd'⟩ := (isPullback_SpecMap_of_isPushout _ _ _ _ p).exists_lift _ _ w
  have wd : represented.map d ≫ W'.map = u := by
    apply (familySquare h).hom_ext
    · have hg : sheafMap (familyMap g) ≫ familyProjection D T =
          familyProjection D T₀ ≫ represented.map l := (familySquare g).w.symm
      change (represented.map d ≫ v ≫ sheafMap (familyMap g)) ≫ _ = _
      rw [Category.assoc, Category.assoc, hg, ← Category.assoc v, vp, ← Category.assoc,
        ← Functor.map_comp, hd', ← Functor.map_comp, hβ]
    · change (represented.map d ≫ v ≫ sheafMap (familyMap g)) ≫ sheafMap (familyMap h) = _
      have hg : sheafMap (familyMap g) ≫ sheafMap (familyMap h) = sheafMap (familyMap (g ≫ h)) := by
        rw [family_comp]; rfl
      rw [Category.assoc, Category.assoc, hg, vh, ← Category.assoc, ← Functor.map_comp,
        ← Category.assoc, hd, hf]
  let U : EtaleChart (familySpace D T) := ⟨_, u, hu⟩
  have et : Etale d := arrow_etale (show U ⟶ W' from ⟨d, wd⟩)
  have fc : Flat (Spec.map c) := MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_SpecMap_of_isPushout _ _ _ _ p) (Flat.SpecMap_iff.mpr V.coefficient_flat)
  obtain ⟨d', rfl⟩ := Spec.map_surjective d
  refine ⟨Flat.SpecMap_iff.mp ?_, a, _, b, c, d', p, Flat.SpecMap_iff.mp inferInstance,
    Spec.map_injective (by rw [Spec.map_comp]; exact hd),
    Spec.map_injective (by rw [Spec.map_comp]; exact hd')⟩
  rw [← hd']
  infer_instance

set_option maxHeartbeats 700000 in
-- Matching the chart, base, and module data unfolds both family pullbacks.
private theorem refine_chart (hE : SpaceComplexAffinePresentations.IsRelativelyPerfect L J R D T' E)
    (U : EtaleChart (familySpace D T)) (x : U.scheme) :
    ∃ (C : RelativeAffineChart T) (i : C.chart ⟶ U), x ∈ Set.range i.schemeMap ∧
      ∃ (V : RelativeAffineChart T') (f : V.B ⟶ C.B), FlatRefinement V.coefficient C.coefficient f ∧
        C.chart.map ≫ sheafMap (familyMap h) = represented.map
          (eqToHom C.scheme_eq ≫ Spec.map f ≫ eqToHom V.scheme_eq.symm) ≫ V.chart.map ∧
        ∃ K : ProperComplexFamilySources.RelativePerfectComplex V.coefficient,
          Nonempty ((affineRestriction L R V).obj E ≅
            associatedEtaleDerived (J V.B) K.complex) := by
  obtain ⟨p, j, _, w, hw⟩ := chart_refinement h U x
  obtain ⟨V, k, ⟨v, hv⟩, K, hK⟩ := hE p.target (p.schemeMap w)
  have := arrow_etale k
  let Y := pullback p.schemeMap k.schemeMap
  let q := pullback.fst p.schemeMap k.schemeMap
  let r := pullback.snd p.schemeMap k.schemeMap
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback p.schemeMap k.schemeMap) w v hv.symm
  let t := chartStructuralMap (familyProjection D T) p.source
  let s := q ≫ t
  have tri : represented.map q ≫ p.source.map ≫ sheafMap (familyMap h) =
      represented.map r ≫ V.chart.map := by
    have hp : p.source.map ≫ sheafMap (familyMap h) = represented.map p.schemeMap ≫ p.target.map :=
      p.commutes
    rw [hp, ← Category.assoc, ← Functor.map_comp,
      show q ≫ p.schemeMap = r ≫ k.schemeMap from pullback.condition,
      Functor.map_comp, Category.assoc, k.commutes]
  have eq : s ≫ h.schemeMap = r ≫ eqToHom V.scheme_eq ≫ Spec.map V.coefficient ≫ V.baseOpen := by
    rw [← V.square]
    apply represented.map_injective
    have ht : represented.map t = p.source.map ≫ familyProjection D T :=
      chartStructuralMap_normalized _ _
    unfold s
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ht,
      chartStructuralMap_normalized (familyProjection D T') V.chart,
      Category.assoc, Category.assoc, (familySquare h).w, ← Category.assoc p.source.map,
      ← Category.assoc, tri, Category.assoc]
  have := V.base_openImmersion
  have hx : s y ∈ h.schemeMap ⁻¹ᵁ V.baseOpen.opensRange := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, eq]
    exact ⟨_, rfl⟩
  obtain ⟨A, l, hl, hlx, hlU⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have sub : Set.range (l ≫ h.schemeMap) ⊆ Set.range V.baseOpen := by
    rintro _ ⟨x', rfl⟩
    exact hlU ⟨x', rfl⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift V.baseOpen _ sub)
  have wa : Spec.map a ≫ V.baseOpen = l ≫ h.schemeMap := by
    rw [ha, IsOpenImmersion.lift_fac]
  obtain ⟨C, m, hm, ⟨z, hz⟩, hmU⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y) (U := s ⁻¹ᵁ l.opensRange) hlx
  have sub' : Set.range (m ≫ s) ⊆ Set.range l := by
    rintro _ ⟨x', rfl⟩
    exact hmU ⟨x', rfl⟩
  obtain ⟨β, hβ⟩ := Spec.map_surjective (IsOpenImmersion.lift l _ sub')
  have wβ : Spec.map β ≫ l = m ≫ s := by rw [hβ, IsOpenImmersion.lift_fac]
  obtain ⟨f, hf⟩ := Spec.map_surjective (m ≫ r ≫ eqToHom V.scheme_eq)
  let u := represented.map (m ≫ q) ≫ p.source.map
  have hu : IsRepresentablyEtale u := chart_comp_etale p.source (m ≫ q)
  have up : u ≫ familyProjection D T = represented.map (Spec.map β ≫ l) := by
    unfold u
    rw [wβ, Category.assoc, ← chartStructuralMap_normalized, ← Functor.map_comp, Category.assoc]
  have uf : u ≫ sheafMap (familyMap h) =
      represented.map (Spec.map f ≫ eqToHom V.scheme_eq.symm) ≫ V.chart.map := by
    unfold u
    rw [hf]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Functor.map_comp,
      tri]
  obtain ⟨hflat, hf'⟩ := flat_refinement h V l a wa u hu β f up uf
  let C' : RelativeAffineChart T := {
    chart := ⟨Spec C, u, hu⟩
    A := A
    B := C
    scheme_eq := rfl
    coefficient := β
    coefficient_flat := hflat
    baseOpen := l
    base_openImmersion := hl
    square := by
      rw [eqToHom_refl, Category.id_comp]
      apply represented.map_injective
      rw [chartStructuralMap_normalized]
      exact up }
  let a' : C'.chart ⟶ p.source := ⟨m ≫ q, rfl⟩
  refine ⟨C', a' ≫ j, ⟨z, ?_⟩, V, f, hf', ?_, K, hK⟩
  · change j.schemeMap (q (m z)) = x
    rw [hz, hy, hw]
  · rw [show C'.scheme_eq = rfl from rfl, eqToHom_refl, Category.id_comp]
    exact uf

private theorem perfect (hE : SpaceComplexAffinePresentations.IsRelativelyPerfect L J R D T' E) :
    SpaceComplexAffinePresentations.IsRelativelyPerfect L J R D T
      ((pull P (familyMap h)).obj E) := by
  intro U x
  obtain ⟨C, i, hx, V, f, hf, w, K, ⟨e⟩⟩ := refine_chart L J R h E hE U x
  obtain ⟨a⟩ := derived_chart P L R h E C V f w
  obtain ⟨K', ⟨b⟩⟩ := derived_affine L J V.coefficient_flat hf K
  exact ⟨C, i, hx, K', ⟨a ≪≫ (etaleDerivedPullback (L.derived (Spec.map f))).mapIso e ≪≫ b⟩⟩

include L R in
private theorem negative (hE : ProperSpaceComplexFamilies.HasNoNegativeFibreExt P D T' E) :
    ProperSpaceComplexFamilies.HasNoNegativeFibreExt P D T ((pull P (familyMap h)).obj E) := by
  intro K _ y i hi
  have e : fieldFamily T K y = fieldFamily T' K (y ≫ h.schemeMap) := by
    unfold fieldFamily
    simp only [Functor.map_comp, Category.assoc, h.commutes]
  have w : fieldFamilyMap T K y ≫ h =
      eqToHom e ≫ fieldFamilyMap T' K (y ≫ h.schemeMap) := by
    have eqMap : ∀ {U V : FamilyTest D} (p : U = V),
        (eqToHom p).schemeMap = eqToHom (congrArg FamilyTest.scheme p) := by
      rintro _ _ rfl
      rfl
    apply ProperCoefficientFunctorMaps.nativeFamilyHom_ext D
    change y ≫ h.schemeMap = (eqToHom e).schemeMap ≫ (y ≫ h.schemeMap)
    rw [eqMap]
    exact (Category.id_comp _).symm
  have test : ∀ {W : FamilyTest D} (a : W ⟶ T') (p : fieldFamily T' K (y ≫ h.schemeMap) = W),
      fieldFamilyMap T' K (y ≫ h.schemeMap) = eqToHom p ≫ a →
      Subsingleton ((pull P (familyMap a)).obj E ⟶ ((pull P (familyMap a)).obj E)⟦i⟧) := by
    intro W a p
    subst W
    rw [eqToHom_refl, Category.id_comp]
    rintro rfl
    exact hE K (y ≫ h.schemeMap) i hi
  have := test (fieldFamilyMap T K y ≫ h) e.symm (by rw [w]; simp)
  obtain ⟨a⟩ := derived_comp P L R (fieldFamilyMap T K y) h E
  exact (a.homCongr ((shiftFunctor _ i).mapIso a)).injective.subsingleton

end MathlibExt.AlgebraicGeometry.SpaceFamily

/-- Both native conditions are preserved by actual derived inverse image under the same X_h. -/
public theorem native_space_complexes_pullback_preserves
    (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}]
    (P : PullbackSystem.{u}) (L : EtalePullbackSystem O)
    (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A) (R : ChartRestrictionSystem O)
    (D : ProperSpaceSituation.{u})
    (T T' : MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies.FamilyTest D) (h : T ⟶ T') :
    MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations.ComplexesPullbackSource
      P L J R h where
  preserves E he := ⟨SpaceFamily.perfect P L J R h E he.1, SpaceFamily.negative P L R h E he.2⟩
