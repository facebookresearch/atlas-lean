/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleComplexes
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Adjunction.Mates
import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
import MathlibExt.AlgebraicGeometry.CoefficientBettiModels
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf
import MathlibExt.AlgebraicGeometry.ReducedGroupSchemesPerfectField

/-!
# Inverse image of bounded constructible complexes

The inverse image of a smooth stratum need not be smooth or even reduced. We stratify
its reduction and assemble the resulting partitions. On each new stratum, the map to
the original stratum pulls back local trivializations of all cohomology sheaves.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

attribute [local instance] HasDerivedCategory.standard

/-- The reduction of the fibre product maps to the original stratum and has the
required inverse image as its range in the source variety. -/
private lemma exists_reduced_preimage {X Y T : ComplexScheme} [hX : IsComplexVariety X]
    [hY : IsComplexVariety Y] [hT : IsComplexVariety T]
    (f : X ⟶ Y) (t : T ⟶ Y) [ht : IsImmersion t.left] :
    ∃ (Z : ComplexScheme) (i : Z ⟶ X) (p : Z ⟶ T), IsComplexVariety Z ∧ IsImmersion i.left ∧
      i ≫ f = p ≫ t ∧ Set.range i.left = f.left ⁻¹' Set.range t.left := by
  have : QuasiCompact (t.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact t.left := QuasiCompact.of_comp t.left Y.hom
  let P := Limits.pullback f.left t.left
  let ι := P.nilradical.subschemeι ≫ pullback.fst f.left t.left
  let π := P.nilradical.subschemeι ≫ pullback.snd f.left t.left
  have w : ι ≫ f.left = π ≫ t.left := by
    simp only [ι, π, Category.assoc, pullback.condition]
  let Z : ComplexScheme := Over.mk (ι ≫ X.hom)
  let i : Z ⟶ X := Over.homMk ι rfl
  let p : Z ⟶ T := Over.homMk π (by
    change π ≫ T.hom = ι ≫ X.hom
    rw [← Over.w t, ← Category.assoc, ← w, Category.assoc, Over.w])
  have hZ : IsComplexVariety Z := by
    have : IsReduced Z.left := inferInstanceAs (IsReduced P.nilradical.subscheme)
    have : IsSeparated Z.hom := inferInstanceAs (IsSeparated (ι ≫ X.hom))
    have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (ι ≫ X.hom))
    have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (ι ≫ X.hom))
    exact IsComplexVariety.of_isReduced Z
  refine ⟨Z, i, p, hZ, inferInstanceAs (IsImmersion ι), ?_, ?_⟩
  · ext1; exact w
  · change Set.range (P.nilradical.subschemeι ≫ pullback.fst f.left t.left) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical, Closeds.coe_top,
      Set.image_univ, Scheme.Pullback.range_fst]

/-- Refine the preimages of the given strata to smooth strata. Each new inclusion
composed with `f` factors through one of the original inclusions. -/
private lemma exists_refinement_of_preimages {X Y : ComplexScheme} [hX : IsComplexVariety X]
    [hY : IsComplexVariety Y] (f : X ⟶ Y) (S : AlgebraicStratification Y) :
    ∃ R : AlgebraicStratification X, ∀ b, ∃ a, ∃ g : R.stratum b ⟶ S.stratum a,
      R.inclusion b ≫ f = g ≫ S.inclusion a := by
  choose Z i p hZ hi hw hr using fun a ↦ exists_reduced_preimage f (S.inclusion a)
  -- Constructibility of the constant complex supplies a smooth partition of each reduction.
  choose R _ using fun a ↦ (constructible_constantSheaf ℚ (Z a) 0).2
  let I := Σ a, Fin (R a).count
  let U (b : I) := (R b.1).stratum b.2
  let u (b : I) : U b ⟶ X := (R b.1).inclusion b.2 ≫ i b.1
  have image (b : I) : Set.range (u b).left =
      (i b.1).left '' Set.range ((R b.1).inclusion b.2).left := by
    unfold u
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  have disj : Pairwise fun b c ↦ Disjoint (Set.range (u b).left) (Set.range (u c).left) := by
    rintro ⟨a, b⟩ ⟨a', c⟩ h
    rw [image, image]
    by_cases h' : a = a'
    · subst a'
      exact Set.disjoint_image_of_injective (i a).left.isEmbedding.injective
        ((R a).disjoint fun e ↦ h (congrArg (Sigma.mk a) e))
    · have hd : Disjoint (Set.range (i a).left) (Set.range (i a').left) := by
        rw [hr, hr]
        exact (S.disjoint h').preimage f.left
      exact hd.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  have cover : (⋃ b, Set.range (u b).left) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (S.cover.ge (Set.mem_univ (f.left x)))
    obtain ⟨z, rfl⟩ := (hr a).ge (show x ∈ f.left ⁻¹' Set.range (S.inclusion a).left from ha)
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ((R a).cover.ge (Set.mem_univ z))
    exact Set.mem_iUnion.mpr ⟨⟨a, b⟩, (image ⟨a, b⟩).ge ⟨z, hb, rfl⟩⟩
  let e := (Fintype.equivFin I).symm
  refine ⟨{ count := Fintype.card I
            stratum := fun b ↦ U (e b)
            variety := fun b ↦ (R (e b).1).variety (e b).2
            inclusion := fun b ↦ u (e b)
            immersion := fun b ↦ IsImmersion.comp _ _
            smooth := fun b ↦ (R (e b).1).smooth (e b).2
            disjoint := disj.comp_of_injective e.injective
            cover := (e.surjective.iUnion_comp fun b ↦ Set.range (u b).left).trans cover }, ?_⟩
  intro b
  refine ⟨(e b).1, (R (e b).1).inclusion (e b).2 ≫ p (e b).1, ?_⟩
  change ((R (e b).1).inclusion (e b).2 ≫ i (e b).1) ≫ f = _
  rw [Category.assoc, hw, Category.assoc]

/-- The two iterated inverse images in a commuting square agree: the corresponding
composites of direct images are identified by the equality of the two paths. -/
private def pullbackSquareIso (k : Type) [hk : Field k] {U X T Y : TopCat.{0}}
    (i : U ⟶ X) (f : X ⟶ Y) (g : U ⟶ T) (t : T ⟶ Y) (w : i ≫ f = g ≫ t) :
    ConstructibleComplexes.pullback k f ⋙ ConstructibleComplexes.pullback k i ≅
      ConstructibleComplexes.pullback k t ⋙ ConstructibleComplexes.pullback k g :=
  (conjugateIsoEquiv
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) t).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g))
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i))).symm
    (eqToIso (congrArg (TopCat.Sheaf.pushforward (ModuleCat.{0} k)) w.symm))

/-- Pull a local trivialization back to the preimage of its open neighbourhood.
We allow the inverse image to be given up to isomorphism. -/
private lemma localSystem_of_pullback_iso (k : Type) [hk : Field k] {X Y : TopCat.{0}}
    (f : X ⟶ Y) {F : CoefficientSheaf k X} {G : CoefficientSheaf k Y}
    (e : F ≅ (ConstructibleComplexes.pullback k f).obj G)
    (hG : ConstructibleComplexes.IsFiniteRankLocalSystem k Y G) :
    ConstructibleComplexes.IsFiniteRankLocalSystem k X F := by
  intro x
  obtain ⟨U, hx, V, hV, ⟨a⟩⟩ := hG (f x)
  let W := (Opens.map f).obj U
  let g : TopCat.of W ⟶ TopCat.of U := TopCat.ofHom (f.hom.restrictPreimage U)
  refine ⟨W, hx, V, hV, ⟨?_⟩⟩
  exact (ConstructibleComplexes.pullback k W.inclusion').mapIso e ≪≫
    (pullbackSquareIso k W.inclusion' f g U.inclusion' rfl).app G ≪≫
    (ConstructibleComplexes.pullback k g).mapIso a ≪≫
    (CoefficientBettiModels.constantPullbackIso k g).app V

/-- The cochain-level comparison for an exact functor descends along localization. -/
private def derivedHomologyIso {C D : Type*} [cC : Category* C] [cD : Category* D]
    [aC : Abelian C] [aD : Abelian D] (F : C ⥤ D) [hF : F.Additive]
    [hL : PreservesFiniteLimits F] [hR : PreservesFiniteColimits F] (j : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D j ≅
      DerivedCategory.homologyFunctor C j ⋙ F := by
  refine (Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) D).preimageIso ?_
  exact Functor.isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D j) ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.homologyFunctorFactors D j) ≪≫
    F.mapHomologicalComplexHomologyIso (.up ℤ) j ≪≫
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C j).symm F

/-- Algebraic inverse image preserves bounded constructibility. -/
public theorem constructible_pullback (k : Type) [Field k]
    (X Y : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y] (f : X ⟶ Y)
    (K : CoefficientDerived k (space Y))
    (hK : ConstructibleComplexes.boundedConstructible k Y K) :
    ConstructibleComplexes.boundedConstructible k X
      ((derivedPullback k (spaceMap f)).obj K) := by
  obtain ⟨⟨l, u, hb⟩, S, hS⟩ := hK
  let F := ConstructibleComplexes.pullback k (spaceMap f)
  constructor
  · refine ⟨l, u, fun j hj ↦ ?_⟩
    exact (F.map_isZero (hb j hj)).of_iso ((derivedHomologyIso F j).app K)
  · obtain ⟨R, hR⟩ := exists_refinement_of_preimages f S
    refine ⟨R, fun b j ↦ ?_⟩
    obtain ⟨a, g, w⟩ := hR b
    have hw := congrArg ComplexAnalytification.functor.map w
    rw [Functor.map_comp, Functor.map_comp] at hw
    refine localSystem_of_pullback_iso k (spaceMap g) ?_ (hS a j)
    exact (ConstructibleComplexes.pullback k (spaceMap (R.inclusion b))).mapIso
      ((derivedHomologyIso F j).app K) ≪≫
      (pullbackSquareIso k (spaceMap (R.inclusion b)) (spaceMap f) (spaceMap g)
        (spaceMap (S.inclusion a)) hw).app _

end WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted
