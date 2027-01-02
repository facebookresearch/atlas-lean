/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexes
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexesLocalSystemCokernel
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexesLocalSystemKernel
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleScalarExtension
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The constant sheaf is bounded constructible

`constructible_constantSheaf`: on a complex variety `X`, the constant sheaf with
coefficients in a field `k`, placed in a single degree `n`, is a bounded
algebraically constructible complex.

Its cohomology vanishes outside degree `n`, and is the constant sheaf in degree `n`.
The inverse image of a constant sheaf is constant, so every cohomology sheaf restricts
to a finite-rank local system on every stratum of any finite partition of `X` into
smooth locally closed subvarieties. Such a partition exists by Noetherian induction on
the closed subsets of `X`: a nonempty closed subset, with its reduced induced scheme
structure, is a reduced scheme of finite type over the perfect field `ℂ`, so its smooth
locus is a dense open subset (generic smoothness), which is the next stratum.

## References

* Alexandru Dimca, *Sheaves in Topology*, Universitext, Springer, 2004,
  Chapters 2–4.
* Mark Andrea A. de Cataldo and Luca Migliorini, *The decomposition theorem,
  perverse sheaves and the topology of algebraic maps*, Bulletin of the American
  Mathematical Society 46 (2009), no. 4, pp. 535–633, §1.5.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes

attribute [local instance] HasDerivedCategory.standard

section Helpers

open TopologicalSpace

/-- A smooth complex variety with a locally closed immersion into `X`. -/
structure SmoothPiece (X : ComplexScheme) where
  /-- The source variety. -/
  T : ComplexScheme
  /-- The source is a complex variety. -/
  variety : IsComplexVariety T
  /-- The immersion, over `ℂ`. -/
  ι : T ⟶ X
  /-- The map is a locally closed immersion. -/
  immersion : IsImmersion ι.left
  /-- The source is smooth over `ℂ`. -/
  smooth : Smooth T.hom

/-- The scheme underlying a complex variety is Noetherian. -/
lemma isNoetherian_left (X : ComplexScheme) [IsComplexVariety X] :
    IsNoetherian X.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  exact {}

/-- Every nonempty closed subset `Z` contains a nonempty relatively open subset which is
the image of a smooth piece. -/
lemma exists_smoothPiece (X : ComplexScheme) [IsComplexVariety X]
    (Z : Closeds X.left) (hZ : (Z : Set X.left).Nonempty) :
    ∃ P : SmoothPiece X, (Set.range P.ι.left).Nonempty ∧
      ∃ O : Set X.left, IsOpen O ∧ Set.range P.ι.left = (Z : Set X.left) ∩ O := by
  obtain ⟨I, hI⟩ : ∃ I, I = Scheme.IdealSheafData.vanishingIdeal Z := ⟨_, rfl⟩
  have hrange : Set.range I.subschemeι = (Z : Set X.left) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hred : IsReduced I.subscheme := by
    have (U : X.left.affineOpens) : IsReduced (I.subschemeCover.openCover.X U) := by
      have : _root_.IsReduced (Γ(X.left, U) ⧸ I.ideal U) := by
        rw [← Ideal.isRadical_iff_quotient_reduced, hI,
          Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _
      change IsReduced (Spec (.of (Γ(X.left, U) ⧸ I.ideal U)))
      infer_instance
    exact @IsReduced.of_openCover _ I.subschemeCover.openCover this
  have : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ X.hom)
  have : LocallyOfFinitePresentation (I.subschemeι ≫ X.hom) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let W := (I.subschemeι ≫ X.hom).smoothLocus
  have hW : (W : Set I.subscheme).Nonempty := by
    obtain ⟨z, hz⟩ := hZ
    rw [← hrange] at hz
    obtain ⟨y, -⟩ := hz
    have : Nonempty I.subscheme := ⟨y⟩
    exact (Scheme.Hom.dense_smoothLocus_of_perfectField (K := ℂ)
      (I.subschemeι ≫ X.hom)).nonempty
  have hsm : Smooth (W.ι ≫ I.subschemeι ≫ X.hom) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact W.ι_preimage_self
  let T : ComplexScheme := Over.mk (W.ι ≫ I.subschemeι ≫ X.hom)
  have hT : IsComplexVariety T := by
    have : IsReduced T.left := show IsReduced W.toScheme from inferInstance
    have : IsSeparated T.hom :=
      show IsSeparated (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    have : LocallyOfFiniteType T.hom :=
      show LocallyOfFiniteType (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    have : QuasiCompact T.hom :=
      show QuasiCompact (W.ι ≫ I.subschemeι ≫ X.hom) from inferInstance
    exact IsComplexVariety.of_isReduced T
  let ι : T ⟶ X := Over.homMk (W.ι ≫ I.subschemeι) (Category.assoc _ _ _)
  have hι : IsImmersion ι.left := show IsImmersion (W.ι ≫ I.subschemeι) from inferInstance
  have hrangeι : Set.range ι.left = I.subschemeι '' (W : Set I.subscheme) := by
    change Set.range (W.ι ≫ I.subschemeι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  obtain ⟨O, hO, hOW⟩ :=
    I.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
  refine ⟨⟨T, hT, ι, hι, hsm⟩, ?_, O, hO, ?_⟩
  · rw [hrangeι]
    exact hW.image _
  · change Set.range ι.left = _
    rw [hrangeι, ← hOW, Set.image_preimage_eq_inter_range, hrange, Set.inter_comm]

/-- Noetherian induction: every closed subset is a finite disjoint union of images of
smooth pieces. -/
private lemma exists_smoothPieces (X : ComplexScheme) [IsComplexVariety X]
    (Z : Closeds X.left) :
    ∃ (n : ℕ) (p : Fin n → SmoothPiece X),
      Pairwise (fun a b ↦ Disjoint (Set.range (p a).ι.left) (Set.range (p b).ι.left)) ∧
        (⋃ a, Set.range (p a).ι.left) = (Z : Set X.left) := by
  have := isNoetherian_left X
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  rcases (Z : Set X.left).eq_empty_or_nonempty with hZ | hZ
  · exact ⟨0, Fin.elim0, fun a ↦ a.elim0, by simp [hZ]⟩
  obtain ⟨P, hPne, O, hO, hPO⟩ := exists_smoothPiece X Z hZ
  let Z' : Closeds X.left := ⟨(Z : Set X.left) ∩ Oᶜ, Z.isClosed.inter hO.isClosed_compl⟩
  have hlt : Z' < Z := by
    refine lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ ?_
    obtain ⟨x, hx⟩ := hPne
    rw [hPO] at hx
    have hx' : x ∈ (Z' : Set X.left) := by rw [he]; exact hx.1
    exact hx'.2 hx.2
  obtain ⟨n, p, hp, hU⟩ := ih Z' hlt
  have hsub (j : Fin n) : Set.range (p j).ι.left ⊆ (Z : Set X.left) ∩ Oᶜ :=
    (Set.subset_iUnion (fun a ↦ Set.range (p a).ι.left) j).trans hU.le
  have hdisj (j : Fin n) : Disjoint (Set.range P.ι.left) (Set.range (p j).ι.left) :=
    Set.disjoint_left.mpr fun _ hx hx' ↦ (hsub j hx').2 (hPO.subset hx).2
  refine ⟨n + 1, Fin.cons P p, ?_, ?_⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact hdisj j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (hdisj i).symm
      | succ j =>
        exact hp fun h ↦ hab (congrArg Fin.succ h)
  · ext x
    have hU' := Set.ext_iff.mp hU x
    simp only [Set.mem_iUnion] at hU'
    simp only [Set.mem_iUnion, Fin.exists_fin_succ]
    change (x ∈ Set.range P.ι.left ∨ ∃ i, x ∈ Set.range (p i).ι.left) ↔ _
    rw [hU', hPO]
    change x ∈ (Z : Set X.left) ∩ O ∨ x ∈ (Z : Set X.left) ∩ Oᶜ ↔ x ∈ (Z : Set X.left)
    constructor
    · rintro (h | h)
      exacts [h.1, h.1]
    · intro h
      by_cases hxO : x ∈ O
      exacts [Or.inl ⟨h, hxO⟩, Or.inr ⟨h, hxO⟩]

/-- Every complex variety has a finite partition into smooth locally closed
subvarieties. -/
private lemma exists_stratification (X : ComplexScheme) [IsComplexVariety X] :
    Nonempty (AlgebraicStratification X) := by
  obtain ⟨n, p, hp, hU⟩ := exists_smoothPieces X ⊤
  exact ⟨{
    count := n
    stratum a := (p a).T
    variety a := (p a).variety
    inclusion a := (p a).ι
    immersion a := (p a).immersion
    smooth a := (p a).smooth
    disjoint := hp
    cover := hU.trans Closeds.coe_top }⟩

private lemma localSystem_of_iso' (k : Type) [Field k] (Z : TopCat.{0})
    (F G : CoefficientSheaf k Z) (e : F ≅ G)
    (hF : ConstructibleComplexes.IsFiniteRankLocalSystem k Z F) :
    ConstructibleComplexes.IsFiniteRankLocalSystem k Z G := by
  intro x
  obtain ⟨U, hx, V, hV, ⟨i⟩⟩ := hF x
  exact ⟨U, hx, V, hV, ⟨(TopCat.Sheaf.pullback (ModuleCat.{0} k)
    (openInclusion Z U)).mapIso e.symm ≪≫ i⟩⟩

/-- A zero sheaf is a finite-rank local system, of rank zero. -/
private lemma localSystem_of_isZero (k : Type) [Field k] (Z : TopCat.{0})
    (F : CoefficientSheaf k Z) (hF : IsZero F) :
    ConstructibleComplexes.IsFiniteRankLocalSystem k Z F := by
  intro x
  have : (TopCat.Sheaf.pullback (ModuleCat.{0} k) (openInclusion Z ⊤)).Additive :=
    ConstructibleComplexes.pullback_additive k _
  have hV : IsZero (ModuleCat.of k (Fin 0 → k)) := ModuleCat.isZero_of_subsingleton _
  refine ⟨⊤, trivial, ModuleCat.of k (Fin 0 → k),
    (inferInstance : FiniteDimensional k (Fin 0 → k)), ⟨?_⟩⟩
  exact (Functor.map_isZero _ hF).iso (Functor.map_isZero _ hV)

/-- The inverse image of a constant sheaf is the constant sheaf, by uniqueness of left
adjoints to global sections. -/
private def pullbackConstantIso (k : Type) [Field k] {Z W : TopCat.{0}} (f : Z ⟶ W)
    (V : ModuleCat.{0} k) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) f).obj
        ((constantSheaf (Opens.grothendieckTopology W) (ModuleCat.{0} k)).obj V) ≅
      (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} k)).obj V :=
  let a := (constantSheafAdj (Opens.grothendieckTopology W) (ModuleCat.{0} k)
    (isTerminalTop (α := Opens W))).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f)
  let b := constantSheafAdj (Opens.grothendieckTopology Z) (ModuleCat.{0} k)
    (isTerminalTop (α := Opens Z))
  (a.leftAdjointUniq b).app V

/-- Cohomology of the single complex computed in the bounded-below derived category. -/
private def homologyPlusSingleIso (k : Type) [Field k] (Z : TopCat.{0}) (n j : ℤ)
    (F : CoefficientSheaf k Z) :
    (DerivedCategory.homologyFunctor _ j).obj
        (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ n).obj F)) ≅
      (DerivedCategory.homologyFunctor _ j).obj ((DerivedCategory.singleFunctor _ n).obj F) :=
  (DerivedCategory.homologyFunctor _ j).mapIso
    ((DerivedCategory.Plus.singleFunctorιIso _ n).app F)

private lemma isZero_homology_single (k : Type) [Field k] (Z : TopCat.{0}) (n j : ℤ)
    (F : CoefficientSheaf k Z) (hj : j ≠ n) :
    IsZero ((DerivedCategory.homologyFunctor _ j).obj
      (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ n).obj F))) :=
  (((DerivedCategory.homologyFunctorFactors _ j).app
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj F)).isZero_iff.mpr
      (HomologicalComplex.isZero_single_obj_homology _ _ F j hj)).of_iso
    (homologyPlusSingleIso k Z n j F)

end Helpers

/-- The constant sheaf of a complex variety, placed in any single degree, is
bounded constructible: a complex variety has a finite partition into smooth
locally closed subvarieties, on which the constant sheaf restricts to a
constant sheaf. -/
public theorem constructible_constantSheaf (k : Type) [Field k]
    (X : ComplexScheme) [IsComplexVariety X] (n : ℤ) :
    ConstructibleComplexes.boundedConstructible k X
      (DerivedCategory.Plus.ι.obj
        ((DerivedCategory.Plus.singleFunctor (CoefficientSheaf k (space X)) n).obj
          ((constantSheaf (Opens.grothendieckTopology (space X)) (ModuleCat.{0} k)).obj
            (ModuleCat.of k k))))
    := by
  obtain ⟨S⟩ := exists_stratification X
  constructor
  · refine ⟨n, n, fun j hj ↦ isZero_homology_single k _ n j _ ?_⟩
    omega
  · refine ⟨S, fun a j ↦ ?_⟩
    rcases eq_or_ne j n with rfl | hj
    · let f := spaceMap (S.inclusion a)
      exact localSystem_of_iso' k _ _ _
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) f).mapIso
          (homologyPlusSingleIso k _ j j _ ≪≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso _ j).app _) ≪≫
          pullbackConstantIso k f (ModuleCat.of k k)).symm
        (isFiniteRankLocalSystem_constantSheaf k _ (ModuleCat.of k k))
    · have : (TopCat.Sheaf.pullback (ModuleCat.{0} k) (spaceMap (S.inclusion a))).Additive :=
        ConstructibleComplexes.pullback_additive k _
      exact localSystem_of_isZero k _ _
        (Functor.map_isZero _ (isZero_homology_single k _ n j _ hj))

end WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted
