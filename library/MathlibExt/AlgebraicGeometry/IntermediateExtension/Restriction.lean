/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Heart
public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Strata

/-!
# Perverse t-exactness of open restriction

For an open immersion of complex varieties, compare stalks of homology by exact
inverse image. For costalks use the derived adjunction on a skyscraper. The underlying
scheme map embeds both supports into the corresponding supports before restriction.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry ComplexAnalytification PerverseSheaves
open CoefficientPerverseModels

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} (j : U ⟶ X) [IsOpenImmersion j.left]

private lemma supportBound {S : Set U.left} {T : Set X.left} (d : ℤ)
    (h : j.left '' S ⊆ T) (ht : SupportDimensionLE X T d) : SupportDimensionLE U S d := by
  unfold SupportDimensionLE at ht ⊢
  split_ifs at ht ⊢
  · rw [ht] at h
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ ha => h (Set.mem_image_of_mem _ ha)
  · have em := j.left.isOpenEmbedding.isEmbedding
    have hm : Set.MapsTo j.left (closure S) (closure T) := by
      intro x hx
      exact (image_closure_subset_closure_image em.continuous).trans (closure_mono h)
        (Set.mem_image_of_mem _ hx)
    exact (em.restrict hm).isInducing.topologicalKrullDim_le.trans ht

variable [IsComplexVariety U] [IsComplexVariety X]

omit [IsOpenImmersion j.left] in
private lemma stalkImage (K : (boundedConstructible X).FullSubcategory) (n : ℤ) :
    j.left '' stalkSupport ℚ U ((restrict j).obj K).obj n ⊆ stalkSupport ℚ X K.obj n := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨spaceMap j p, fun hz => hp ?_, rfl⟩
  let F := ConstructibleComplexes.pullback ℚ (spaceMap j)
  let S := TopCat.Sheaf.forget (ModuleCat.{0} ℚ) (space U) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) p
  exact hz.of_iso (S.mapIso (homologyIso F K.obj n) ≪≫
    (stalkPullback (spaceMap j) p).app _)

private def skyscraperIso (p : space U) :
    (extension (openEmbedding j)).mapDerivedCategory.obj (coefficientSkyscraper ℚ U p) ≅
      coefficientSkyscraper ℚ X (spaceMap j p) := by
  classical
  let A := ModuleCat.of ℚ ℚ
  exact ((extension (openEmbedding j)).mapDerivedCategorySingleFunctor 0).app
      (skyscraperSheaf p A) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (extensionSkyscraper (openEmbedding j) p A)

private lemma costalkImage (K : (boundedConstructible X).FullSubcategory) (n : ℤ) :
    j.left '' costalkSupport ℚ U ((restrict j).obj K).obj n ⊆ costalkSupport ℚ X K.obj n := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨spaceMap j p, fun hz => hp ?_, rfl⟩
  let R := (ConstructibleComplexes.pullback ℚ (spaceMap j)).mapDerivedCategory
  let e := (derivedAdjunction (adjunction (openEmbedding j))).homEquiv
    (coefficientSkyscraper ℚ U p) (K.obj⟦n⟧)
  exact ((Iso.homCongr (skyscraperIso j p).symm (Iso.refl (K.obj⟦n⟧))).trans
    (e.trans (Iso.homCongr (Iso.refl _) ((R.commShiftIso n).app K.obj)))).subsingleton_congr.mp hz

variable [PerverseSheafTheory U] [PerverseSheafTheory X]

/-- For an open immersion of complex varieties equipped with the characterized rational
perverse t-structures, restriction of bounded constructible complexes is t-exact. -/
instance restrictTExact :
    (restrict j).TExact (perverseTStructure X) (perverseTStructure U) where
  rightTExact := Functor.RightTExact.mk _ _ _ fun K hK => by
    constructor
    apply (CoefficientPerverseTheory.le_iff (k := ℚ) (X := U) _ _).mpr
    intro n
    exact supportBound j _ (stalkImage j K n)
      ((CoefficientPerverseTheory.le_iff (k := ℚ) (X := X) K 0).mp hK.le n)
  leftTExact := Functor.LeftTExact.mk _ _ _ fun K hK => by
    constructor
    apply (CoefficientPerverseTheory.ge_iff (k := ℚ) (X := U) _ _).mpr
    intro n
    exact supportBound j _ (costalkImage j K n)
      ((CoefficientPerverseTheory.ge_iff (k := ℚ) (X := X) K 0).mp hK.ge n)

end MathlibExt.AlgebraicGeometry.IntermediateExtension
