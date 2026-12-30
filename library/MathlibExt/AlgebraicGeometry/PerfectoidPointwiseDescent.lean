/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
public import MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
import MathlibExt.AlgebraicGeometry.DiamondRelationKernelPair
import MathlibExt.AlgebraicGeometry.PerfectoidAffineSections
import MathlibExt.AlgebraicGeometry.PerfectoidPointwiseSections
import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact

/-!
# Pointwise descent of sections of perfectoid spaces

A section of a perfectoid space over an affine perfectoid is determined by its restrictions to
valued field pairs, and a section over a cover descends when it does so at such pairs.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory CategoryTheory.Limits Opposite
open AffinePerfectoidVSite PerfectoidLocalModels PerfectoidDiamondModels
open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- Maps from a valued field pair that agree after composition with some `a : T ⟶ M` are equal. -/
theorem IsClosedPoint.cancel {M : Affine p} {m : Space p M} (hm : IsClosedPoint M m)
    {T A : Affine p} (a : T ⟶ M) {f g : M ⟶ A} (h : a ≫ f = a ≫ g) : f = g := by
  let _ := hm.1.toField
  have : Nontrivial T.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  apply RingMap.ext
  ext r
  apply a.hom.injective
  exact congrArg (fun k : T ⟶ A ↦ k.hom r) h

/-- A point of `M` lifts to a space whose map to the covered `T` lies in the covering sieve. -/
theorem exists_point_lift {T : Affine p} {S : Sieve T} (hS : S ∈ topology p T) {M : Affine p}
    (m : Space p M) (u : M ⟶ T) :
    ∃ (N : Affine p) (a : N ⟶ M) (n : Space p N), S (a ≫ u) ∧ spaceMap p a n = m := by
  obtain ⟨I, _, U, f, hf, hc⟩ : FiniteOnPoints p (S.pullback u) :=
    finiteOnPoints_of_mem p ((topology p).pullback_stable u hS)
  obtain ⟨i, n, hn⟩ := hc m
  exact ⟨U i, f i, n, hf i, hn⟩

private theorem hom_ext_of_covering {T A : Affine p} {f g : T ⟶ A} {S : Sieve T}
    (hS : S ∈ topology p T) (h : ∀ ⦃U⦄ (u : U ⟶ T), S u → u ≫ f = u ≫ g) : f = g := by
  refine hom_ext_of_points f g fun M m hm u ↦ ?_
  obtain ⟨N, a, -, ha, -⟩ := exists_point_lift hS m u
  exact IsClosedPoint.cancel hm a (by simpa only [Category.assoc] using h _ ha)

/-- The section of the sheaf of `A` given by a morphism. -/
private def homSection {T A : Affine p} (k : T ⟶ A) : (affineSheaf p A).obj.obj (op T) :=
  affineSections p (affineMap p k)

private theorem homSection_eq {T A : Affine p} (k : T ⟶ A) :
    homSection k = (toSheafify (topology p) (yoneda.obj A ⋙ liftTypes)).app (op T)
      (show (yoneda.obj A ⋙ liftTypes).obj (op T) from ULift.up k) := by
  let adj := sheafificationAdjunction (topology p) (Type 1)
  have e : homSection k = uliftYonedaEquiv.{1} (adj.homEquiv _ _ (affineMap p k)) := rfl
  rw [e]
  have e' : adj.homEquiv (uliftYoneda.{1}.obj T) (affineSheaf p A) (affineMap p k) =
      uliftYoneda.{1}.map k ≫ toSheafify (topology p) (yoneda.obj A ⋙ liftTypes) := by
    refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
    exact (adj.unit.naturality (uliftYoneda.{1}.map k)).symm
  refine (congrArg uliftYonedaEquiv.{1} e').trans ?_
  change (toSheafify (topology p) (yoneda.obj A ⋙ liftTypes)).app (op T)
    (ULift.up (𝟙 T ≫ k)) = _
  rw [Category.id_comp]

/-- A map of affine perfectoids is determined by the induced map of v-sheaves. -/
theorem affineMap_injective {T A : Affine p} {f g : T ⟶ A} (h : affineMap p f = affineMap p g) :
    f = g := by
  let η := toSheafify (topology p) (yoneda.obj A ⋙ liftTypes)
  have e := (homSection_eq f).symm.trans ((congrArg (affineSections p) h).trans (homSection_eq g))
  exact hom_ext_of_covering (Presheaf.equalizerSieve_mem (topology p) η _ _ e)
    fun U u hu ↦ congrArg ULift.down hu

private theorem isVCover_rational {T : Affine p} {I : Type 1} (D : I → RationalModel p T)
    (h : ∀ t, ∃ i, t ∈ Set.range (D i).map.spa) :
    IsVCover p T (fun i ↦ (D i).affine) (fun i ↦ (D i).map) := by
  intro W hW
  obtain ⟨J, hJ⟩ := hW.elim_finite_subcover (fun i ↦ Set.range (D i).map.spa)
    (fun i ↦ (D i).embedding.isOpen_range) (fun t _ ↦ Set.mem_iUnion.2 (h t))
  refine ⟨J, fun i ↦ ⟨(D i).map.spa ⁻¹' W, W.isOpen.preimage (D i).map.continuous_spa⟩,
    fun i _ ↦ (D i).map.isCompact_preimage_spa W.isOpen hW, ?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, y, rfl⟩ := Set.mem_iUnion₂.1 (hJ ht)
    exact Set.mem_iUnion₂.2 ⟨i, hi, y, ht, rfl⟩
  · intro ht
    obtain ⟨i, -, y, hy, rfl⟩ := Set.mem_iUnion₂.1 ht
    exact hy

/-- A finite family jointly surjective on points is a v-cover. -/
theorem isVCover_of_finite (p : ℕ) [Fact p.Prime] {P : Affine p} {I : Type 1} [Finite I]
    (T : I → Affine p) (f : ∀ i, T i ⟶ P) (h : ∀ x, ∃ i y, spaceMap p (f i) y = x) :
    IsVCover p P T f := by
  have := Fintype.ofFinite I
  intro W hW
  refine ⟨Finset.univ, fun i ↦ ⟨spaceMap p (f i) ⁻¹' W,
    W.isOpen.preimage (continuous_spaceMap p _)⟩,
    fun i _ ↦ (f i).isCompact_preimage_spa W.isOpen hW, Set.ext fun x ↦ ?_⟩
  rw [Set.mem_iUnion₂]
  constructor
  · intro hx
    obtain ⟨i, y, rfl⟩ := h x
    exact ⟨i, Finset.mem_univ _, y, hx, rfl⟩
  · rintro ⟨i, _, y, hy, rfl⟩
    exact hy

/-- A map that is surjective on points is a v-cover. -/
theorem isVCover_of_surjective {Q T : Affine p} (h : Q ⟶ T)
    (hs : Function.Surjective (spaceMap p h)) :
    IsVCover p T (fun _ : PUnit.{2} ↦ Q) (fun _ ↦ h) :=
  isVCover_of_finite p _ _ fun x ↦ ⟨PUnit.unit, hs x⟩

/-- The induced maps of v-sheaves respect composition. This is a corollary of
`(PerfectoidSliceSites.affineFunctor p).map_comp`, stated for `affineMap`. -/
theorem affineMap_comp {U T A : Affine p} (u : U ⟶ T) (v : T ⟶ A) :
    affineMap p (u ≫ v) = affineMap p u ≫ affineMap p v :=
  (PerfectoidSliceSites.affineFunctor p).map_comp u v

-- A map into the sheaf of `A` is given by morphisms on a cover.
private theorem exists_hom_local {T A : Affine p} (z : affineSheaf p T ⟶ affineSheaf p A) :
    ∃ S ∈ topology p T, ∀ ⦃U⦄ (u : U ⟶ T), S u →
      ∃ g : U ⟶ A, affineMap p g = affineMap p u ≫ z := by
  let η := toSheafify (topology p) (yoneda.obj A ⋙ liftTypes)
  refine ⟨_, Presheaf.imageSieve_mem (topology p) η (affineSections p z), ?_⟩
  rintro U u ⟨g, hg⟩
  refine ⟨ULift.down g, (affineSections p).injective ?_⟩
  exact (homSection_eq _).trans (hg.trans (affineSections_precomp p u z).symm)

-- A map into the target of a jointly epimorphic family from affine perfectoids lifts to the family
-- on a cover.
private theorem exists_lift_local {I : Type 1} {A : I → Affine p} {F : VSheaf p}
    {f : ∀ i, affineSheaf p (A i) ⟶ F} (hf : JointlyEpi p (fun i ↦ affineSheaf p (A i)) f)
    {T : Affine p} (a : affineSheaf p T ⟶ F) :
    ∃ S ∈ topology p T, ∀ ⦃U⦄ (u : U ⟶ T), S u →
      ∃ (i : I) (g : U ⟶ A i), affineMap p g ≫ f i = affineMap p u ≫ a := by
  obtain ⟨S, hS, h⟩ := jointlyEpi_local p hf a
  let R : Sieve T :=
    { arrows U u := ∃ (i : I) (g : U ⟶ A i), affineMap p g ≫ f i = affineMap p u ≫ a
      downward_closed := by
        rintro U V u ⟨i, g, e⟩ v
        refine ⟨i, v ≫ g, ?_⟩
        rw [affineMap_comp, affineMap_comp, Category.assoc, e, Category.assoc] }
  refine ⟨R, (topology p).transitive hS R fun U u hu ↦ ?_, fun _ _ ↦ id⟩
  obtain ⟨i, z, hz⟩ := h u hu
  obtain ⟨S', hS', h'⟩ := exists_hom_local z
  refine (topology p).superset_covering (fun V v hv ↦ ?_) hS'
  obtain ⟨g, hg⟩ := h' v hv
  exact ⟨i, g, by rw [hg, Category.assoc, hz, affineMap_comp, Category.assoc]⟩

-- A section over `T` which lifts to an open chart along `w : M ⟶ T` lifts to it on a rational
-- subset of `T` containing the image of a given point of `M`.
/-- A lift to an open chart over `M` gives one on a rational subset around a given image point. -/
theorem exists_rational_lift {A T M : Affine p} {F : VSheaf p} {m : affineSheaf p A ⟶ F}
    (hm : IsOpenChart p m) (b : affineSheaf p T ⟶ F) (w : M ⟶ T) (x : Space p M)
    (z : affineSheaf p M ⟶ affineSheaf p A) (hz : z ≫ m = affineMap p w ≫ b) :
    ∃ (D : RationalModel p T) (g : D.affine ⟶ A),
      affineMap p g ≫ m = affineMap p D.map ≫ b ∧ spaceMap p w x ∈ Set.range D.map.spa := by
  obtain ⟨I, D, g, hg, he⟩ := hm.2 T b
  obtain ⟨S, hS, hs⟩ := exists_lift_local he (pullback.lift z (affineMap p w) hz)
  obtain ⟨N, a, n, ha, rfl⟩ := exists_point_lift hS x (𝟙 M)
  obtain ⟨i, k, hk⟩ := hs _ ha
  have e : k ≫ (D i).map = a ≫ w := by
    apply affineMap_injective
    have := congrArg (· ≫ pullback.snd m b) hk
    simpa only [Category.comp_id, Category.assoc, chartLift, pullback.lift_snd,
      ← affineMap_comp] using this
  exact ⟨D i, g i, hg i, spaceMap p k n, congrArg (fun q : N ⟶ T ↦ spaceMap p q n) e⟩

-- Sections of a perfectoid space over an affine perfectoid are determined at valued field
-- pairs.
private theorem sections_ext (X : PerfectoidSpace p) {T : Affine p}
    (a b : affineSheaf p T ⟶ X.sheaf)
    (h : ∀ (M : Affine p) (m : Space p M), IsClosedPoint M m → ∀ u : M ⟶ T,
      affineMap p u ≫ a = affineMap p u ≫ b) : a = b := by
  obtain ⟨S, hS, hs⟩ := exists_lift_local X.atlas.covers a
  apply (affineSections p).injective
  have hX := (isSheaf_iff_isSheaf_of_type _ _).1 X.sheaf.property
  refine (hX S hS).isSeparatedFor.ext fun U u hu ↦ ?_
  obtain ⟨i, g, hg⟩ := hs u hu
  have hl (t : ULift.{1} (Space p U)) : ∃ (D : RationalModel p U)
      (g' : D.affine ⟶ X.atlas.affine i), affineMap p g' ≫ X.atlas.chart i =
        affineMap p D.map ≫ affineMap p u ≫ b ∧ t.down ∈ Set.range D.map.spa := by
    obtain ⟨M, w, m, hm, hw, -⟩ := exists_geometricPoint U t.down
    exact hw ▸ exists_rational_lift (X.atlas.open_chart i) _ w m (affineMap p (w ≫ g)) (by
      rw [affineMap_comp, Category.assoc, hg, ← Category.assoc, ← affineMap_comp, h M m hm,
        affineMap_comp, Category.assoc])
  choose D g' hg' hD using hl
  have key : affineMap p u ≫ a = affineMap p u ≫ b := by
    apply (affineSections p).injective
    refine (hX _ (cover_mem p U _ _ (isVCover_rational D fun t ↦
      ⟨⟨t⟩, hD ⟨t⟩⟩))).isSeparatedFor.ext ?_
    rintro V v ⟨W, v', -, ⟨k⟩, rfl⟩
    have e : (D k).map ≫ g = g' k := by
      refine hom_ext_of_points _ _ fun M m hm w ↦ affineMap_injective ?_
      have : Mono (X.atlas.chart i) := (X.atlas.open_chart i).1
      apply (cancel_mono (X.atlas.chart i)).1
      have h' := h M m hm (w ≫ (D k).map ≫ u)
      simp only [affineMap_comp, Category.assoc] at h' ⊢
      rw [hg, hg', h']
    have e' : affineMap p (D k).map ≫ affineMap p u ≫ a =
        affineMap p (D k).map ≫ affineMap p u ≫ b := by
      rw [← hg, ← hg', ← Category.assoc, ← affineMap_comp, e]
    rw [← affineSections_precomp, ← affineSections_precomp]
    refine congrArg (affineSections p) ?_
    rw [affineMap_comp, Category.assoc, Category.assoc]
    exact congrArg (fun q ↦ affineMap p v' ≫ q) e'
  exact (affineSections_precomp p u a).symm.trans
    ((congrArg (affineSections p) key).trans (affineSections_precomp p u b))

open PerfectoidSliceSites in
variable (p) in
/-- A diamond relation is the kernel pair of its v-quotient map. This is a corollary of
`PerfectoidSliceSites.relationToKernelIsIso`, stated as a pullback square. -/
theorem isKernelPair_quotientAtlas (R : Relation p) :
    IsKernelPair (quotientAtlas p R) R.source R.target := by
  have := relationToKernelIsIso p R
  exact IsPullback.of_iso_pullback ⟨coequalizer.condition _ _⟩ (asIso (relationToKernel p R))
    (relationToKernel_fst p R) (relationToKernel_snd p R)

/-- A section over `Q` descends along a surjection to `T` if it does so at valued field pairs. -/
theorem descend_of_points (X : PerfectoidSpace p) {Q T : Affine p} (h : Q ⟶ T)
    (hs : Function.Surjective (spaceMap p h)) (x : X.sheaf.obj.obj (op Q))
    (H : ∀ (M : Affine p) (m : Space p M), IsClosedPoint M m → ∀ q₁ q₂ : M ⟶ Q,
      q₁ ≫ h = q₂ ≫ h → X.sheaf.obj.map q₁.op x = X.sheaf.obj.map q₂.op x) :
    ∃ y : X.sheaf.obj.obj (op T), X.sheaf.obj.map h.op y = x := by
  have hc := cover_mem p T _ _ (isVCover_of_surjective h hs)
  have hX := ((isSheaf_iff_isSheaf_of_type _ _).1 X.sheaf.property) _ hc
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hX
  obtain ⟨y, hy, -⟩ := hX (fun _ ↦ x) fun _ _ Z g₁ g₂ e ↦ by
    apply (affineSections p).symm.injective
    refine sections_ext X _ _ fun M m hm u ↦ (affineSections p).injective ?_
    rw [affineSections_precomp, affineSections_precomp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    have := H M m hm (u ≫ g₁) (u ≫ g₂) (by rw [Category.assoc, e, Category.assoc])
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using this
  exact ⟨y, hy PUnit.unit⟩

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
