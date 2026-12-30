/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IntermediateExtension.Derived
public import MathlibExt.AlgebraicGeometry.IntermediateExtension.OpenPoints
import MathlibExt.AlgebraicGeometry.ReducedGroupSchemesPerfectField
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf

/-!
# Bounded constructibility of extension by zero

Join the given strata of the open subscheme to a smooth partition of its reduced
closed complement. On the first pieces use the unit and on the second use zero stalks.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntermediateExtension

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry ComplexAnalytification PerverseSheaves

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} (j : U ⟶ X) [IsOpenImmersion j.left]

private lemma complement [IsComplexVariety X] :
    ∃ (Z : ComplexScheme) (i : Z ⟶ X), IsComplexVariety Z ∧ IsClosedImmersion i.left ∧
      Set.range i.left = (Set.range j.left)ᶜ := by
  let B : TopologicalSpace.Closeds X.left :=
    ⟨(Set.range j.left)ᶜ, j.left.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Scheme.IdealSheafData.vanishingIdeal B := ⟨_, rfl⟩
  let i := I.radical.subschemeι
  let Z : ComplexScheme := Over.mk (i ≫ X.hom)
  have hZ : IsComplexVariety Z := by
    have : IsReduced Z.left := inferInstanceAs (IsReduced I.radical.subscheme)
    have : IsSeparated Z.hom := inferInstanceAs (IsSeparated (i ≫ X.hom))
    have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ X.hom))
    have : QuasiCompact Z.hom := inferInstanceAs (QuasiCompact (i ≫ X.hom))
    exact IsComplexVariety.of_isReduced Z
  refine ⟨Z, Over.homMk i rfl, hZ, inferInstanceAs (IsClosedImmersion i), ?_⟩
  change Set.range I.radical.subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_radical, hI]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal B

private lemma partition {Z : ComplexScheme} (i : Z ⟶ X) [IsClosedImmersion i.left]
    (hi : Set.range i.left = (Set.range j.left)ᶜ)
    (S : AlgebraicStratification U) (T : AlgebraicStratification Z)
    (P : ∀ {Y : ComplexScheme}, (Y ⟶ X) → Prop)
    (hS : ∀ a, P (S.inclusion a ≫ j)) (hT : ∀ b, P (T.inclusion b ≫ i)) :
    ∃ R : AlgebraicStratification X, ∀ a, P (R.inclusion a) := by
  let A := Fin S.count ⊕ Fin T.count
  let f : A → Over X := Sum.elim (fun a => Over.mk (S.inclusion a ≫ j))
    (fun b => Over.mk (T.inclusion b ≫ i))
  have left (a) : Set.range (f (.inl a)).hom.left =
      j.left '' Set.range (S.inclusion a).left :=
    Set.range_comp j.left (S.inclusion a).left
  have right (b) : Set.range (f (.inr b)).hom.left =
      i.left '' Set.range (T.inclusion b).left :=
    Set.range_comp i.left (T.inclusion b).left
  have mixed (a b) : Disjoint (Set.range (f (.inl a)).hom.left)
      (Set.range (f (.inr b)).hom.left) := by
    rw [left, right]
    exact Disjoint.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
      (by rw [hi]; exact disjoint_compl_right)
  have hd : Pairwise fun a b => Disjoint (Set.range (f a).hom.left)
      (Set.range (f b).hom.left) := by
    rintro (a | a) (b | b) hab
    · rw [left, left]
      exact Set.disjoint_image_of_injective j.left.isOpenEmbedding.injective
        (S.disjoint (fun e => hab (congrArg Sum.inl e)))
    · exact mixed a b
    · exact (mixed b a).symm
    · rw [right, right]
      exact Set.disjoint_image_of_injective i.left.isClosedEmbedding.injective
        (T.disjoint (fun e => hab (congrArg Sum.inr e)))
  have hc (x : X.left) : ∃ a, x ∈ Set.range (f a).hom.left := by
    by_cases hx : x ∈ Set.range j.left
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (S.cover.symm ▸ Set.mem_univ u :
        u ∈ ⋃ a, Set.range (S.inclusion a).left)
      exact ⟨.inl a, (left a).symm ▸ Set.mem_image_of_mem _ ha⟩
    · obtain ⟨z, rfl⟩ := (show x ∈ Set.range i.left by rw [hi]; exact hx)
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (T.cover.symm ▸ Set.mem_univ z :
        z ∈ ⋃ b, Set.range (T.inclusion b).left)
      exact ⟨.inr b, (right b).symm ▸ Set.mem_image_of_mem _ hb⟩
  have hv (a : A) : IsComplexVariety (f a).left ∧ IsImmersion (f a).hom.left ∧
      Smooth (f a).left.hom ∧ P (f a).hom := by
    cases a with
    | inl a =>
      exact ⟨S.variety a, inferInstanceAs (IsImmersion ((S.inclusion a).left ≫ j.left)),
        S.smooth a, hS a⟩
    | inr b =>
      exact ⟨T.variety b, inferInstanceAs (IsImmersion ((T.inclusion b).left ≫ i.left)),
        T.smooth b, hT b⟩
  let e := (Fintype.equivFin A).symm
  refine ⟨{
    count := Fintype.card A
    stratum a := (f (e a)).left
    inclusion a := (f (e a)).hom
    variety a := (hv _).1
    immersion a := (hv _).2.1
    smooth a := (hv _).2.2.1
    disjoint := fun _ _ h => hd (e.injective.ne h)
    cover := ?_ }, fun a => (hv (e a)).2.2.2⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a, ha⟩ := hc x
  obtain ⟨b, rfl⟩ := e.surjective a
  exact Set.mem_iUnion.mpr ⟨b, ha⟩

private lemma inside {Y : ComplexScheme} (i : Y ⟶ U) (F : RationalSheaf (space U))
    (hf : IsFiniteRankLocalSystem (space Y)
      ((ConstructibleComplexes.pullback ℚ (spaceMap i)).obj F)) :
    IsFiniteRankLocalSystem (space Y) ((ConstructibleComplexes.pullback ℚ
      (spaceMap (i ≫ j))).obj ((extension (openEmbedding j)).obj F)) := by
  let a {A B : TopCat.{0}} (f : A ⟶ B) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) f
  let e : ConstructibleComplexes.pullback ℚ (spaceMap i ≫ spaceMap j) ≅
      ConstructibleComplexes.pullback ℚ (spaceMap j) ⋙
        ConstructibleComplexes.pullback ℚ (spaceMap i) :=
    (a (spaceMap i ≫ spaceMap j)).leftAdjointUniq ((a (spaceMap j)).comp (a (spaceMap i)))
  have eq : spaceMap (i ≫ j) = spaceMap i ≫ spaceMap j :=
    ComplexAnalytification.functor.map_comp _ _
  rw [eq]
  let b := e.app ((extension (openEmbedding j)).obj F) ≪≫
    (ConstructibleComplexes.pullback ℚ (spaceMap i)).mapIso
      ((asIso (adjunction (openEmbedding j)).unit).app F).symm
  intro p
  obtain ⟨W, hp, V, hV, ⟨c⟩⟩ := hf p
  exact ⟨W, hp, V, hV,
    ⟨(ConstructibleComplexes.pullback ℚ (openInclusion _ W)).mapIso b ≪≫ c⟩⟩

private lemma outside {Y : ComplexScheme} (i : Y ⟶ X)
    (hi : ∀ y, i.left y ∉ Set.range j.left) (F : RationalSheaf (space U)) :
    IsFiniteRankLocalSystem (space Y) ((ConstructibleComplexes.pullback ℚ
      (spaceMap i)).obj ((extension (openEmbedding j)).obj F)) := by
  let G := (extension (openEmbedding j)).obj F
  have hz : IsZero ((ConstructibleComplexes.pullback ℚ (spaceMap i)).obj G) := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
    intro p
    refine IsZero.of_iso (stalkExtensionZero (openEmbedding j) F (spaceMap i p) ?_)
      ((stalkPullback (spaceMap i) p).app G)
    rintro ⟨q, hq⟩
    exact hi (ComplexPoints.schemePoint p) ⟨ComplexPoints.schemePoint q,
      congrArg ComplexPoints.schemePoint hq⟩
  intro p
  let V := ModuleCat.of ℚ (Fin 0 → ℚ)
  have hv : IsZero V := ModuleCat.isZero_of_subsingleton _
  refine ⟨⊤, trivial, V, inferInstanceAs (FiniteDimensional ℚ (Fin 0 → ℚ)), ⟨?_⟩⟩
  have := ConstructibleComplexes.pullback_additive ℚ (openInclusion (space Y) ⊤)
  exact ((ConstructibleComplexes.pullback ℚ (openInclusion (space Y) ⊤)).map_isZero hz).iso
    (Functor.map_isZero _ hv)

/-- Derived extension by zero of rational sheaves along an open immersion into a complex
variety sends every bounded constructible complex to a bounded constructible complex. -/
theorem constructible [IsComplexVariety X]
    (K : (boundedConstructible U).FullSubcategory) :
    boundedConstructible X ((extension (openEmbedding j)).mapDerivedCategory.obj K.obj) := by
  let E := extension (openEmbedding j)
  obtain ⟨⟨a, b, hb⟩, S, hS⟩ := K.property
  refine ⟨⟨a, b, fun n hn => (E.map_isZero (hb n hn)).of_iso (homologyIso E K.obj n)⟩, ?_⟩
  obtain ⟨Z, i, hZ, hi, hr⟩ := complement j
  obtain ⟨T, _⟩ :=
    (WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted.constructible_constantSheaf
      ℚ Z 0).2
  let P := fun {Y : ComplexScheme} (f : Y ⟶ X) => ∀ n : ℤ, IsFiniteRankLocalSystem (space Y)
    ((ConstructibleComplexes.pullback ℚ (spaceMap f)).obj
      (E.obj ((DerivedCategory.homologyFunctor _ n).obj K.obj)))
  obtain ⟨R, hR⟩ := partition j i hr S T (@P) (fun c n => inside j _ _ (hS c n))
    (fun c n => outside j (T.inclusion c ≫ i)
      (fun y => (show i.left ((T.inclusion c).left y) ∈ (Set.range j.left)ᶜ by
        rw [← hr]; exact Set.mem_range_self _)) _)
  refine ⟨R, fun c n p => ?_⟩
  obtain ⟨W, hp, V, hV, ⟨e⟩⟩ := hR c n p
  let F := ConstructibleComplexes.pullback ℚ (spaceMap (R.inclusion c))
  let G := ConstructibleComplexes.pullback ℚ (openInclusion _ W)
  exact ⟨W, hp, V, hV, ⟨G.mapIso (F.mapIso (homologyIso E K.obj n)) ≪≫ e⟩⟩

end MathlibExt.AlgebraicGeometry.IntermediateExtension
