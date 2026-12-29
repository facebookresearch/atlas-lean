/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
import MathlibExt.AlgebraicGeometry.PerfectoidAffineSections
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleHull
import MathlibExt.AlgebraicGeometry.PerfectoidPointwiseDescent

/-!
# The pro-étale and v-sheaf quotients of a diamond presentation

For a representable pro-étale equivalence relation on a perfectoid space of characteristic `p`,
the comparison from its pro-étale quotient to its v-quotient is an isomorphism of pro-étale
sheaves.

## References

[P. Scholze, *Étale cohomology of diamonds* (Proposition 11.9, p. 56)][scholzeDiamondsV4].
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory CategoryTheory.Limits Opposite
open AffinePerfectoidVSite PerfectoidLocalModels PerfectoidDiamondModels PerfectoidSliceSites

variable (p : ℕ) [Fact p.Prime]

-- The quotient comparison after the pro-étale quotient map is the v-quotient map.
private theorem π_quotientComparison (R : Relation p) :
    coequalizer.π ((forgetToProEtale p).map R.source) ((forgetToProEtale p).map R.target) ≫
      quotientComparison p R = (forgetToProEtale p).map (quotientAtlas p R) :=
  coequalizer.π_desc _ _

-- Two sections of `X` with the same image in the v-quotient are the two legs of one section of
-- the relation.
private theorem exists_relation_of_quotientAtlas_eq (R : Relation p) {Y : Affine p}
    (x₁ x₂ : R.X.sheaf.obj.obj (op Y))
    (h : (quotientAtlas p R).hom.app (op Y) x₁ = (quotientAtlas p R).hom.app (op Y) x₂) :
    ∃ r : R.R.sheaf.obj.obj (op Y),
      R.source.hom.app (op Y) r = x₁ ∧ R.target.hom.app (op Y) r = x₂ :=
  Types.exists_of_isPullback ((isKernelPair_quotientAtlas p R).map
    (sheafToPresheaf (topology p) (Type 1) ⋙ (evaluation _ _).obj (op Y))) x₁ x₂ h

-- The quotient comparison is a monomorphism of pro-étale sheaves.
private theorem quotientComparison_mono (R : Relation p) : Mono (quotientComparison p R) := by
  let π := coequalizer.π ((forgetToProEtale p).map R.source) ((forgetToProEtale p).map R.target)
  have : Sheaf.IsLocallySurjective π := (Sheaf.isLocallySurjective_iff_epi π).2 inferInstance
  have hc {Y : Affine p} (z : R.X.sheaf.obj.obj (op Y)) :
      (quotientComparison p R).hom.app (op Y) (π.hom.app (op Y) z) =
        (quotientAtlas p R).hom.app (op Y) z :=
    congr_arg (fun φ ↦ φ.hom.app (op Y) z) (π_quotientComparison p R)
  have : Sheaf.IsLocallyInjective (quotientComparison p R) := ⟨fun {P} x y hxy ↦ by
    refine (proEtaleTopology p).superset_covering ?_
      ((proEtaleTopology p).intersection_covering
        (Presheaf.imageSieve_mem _ π.hom x) (Presheaf.imageSieve_mem _ π.hom y))
    rintro Y f ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    have key : (quotientAtlas p R).hom.app (op Y) x₁ = (quotientAtlas p R).hom.app (op Y) x₂ := by
      refine (hc x₁).symm.trans (Eq.trans ?_ (hc x₂))
      refine (congrArg (fun z ↦ (quotientComparison p R).hom.app (op Y) z) hx₁).trans
        (Eq.trans ?_ (congrArg (fun z ↦ (quotientComparison p R).hom.app (op Y) z) hx₂).symm)
      exact (NatTrans.naturality_apply (quotientComparison p R).hom f.op x).trans
        ((congrArg _ hxy).trans
          (NatTrans.naturality_apply (quotientComparison p R).hom f.op y).symm)
    obtain ⟨r, rfl, rfl⟩ := exists_relation_of_quotientAtlas_eq p R x₁ x₂ key
    refine hx₁.symm.trans (Eq.trans ?_ hx₂)
    exact congr_arg
      (fun φ : (forgetToProEtale p).obj R.R.sheaf ⟶ proEtaleQuotient p R ↦ φ.hom.app (op Y) r)
      (coequalizer.condition ((forgetToProEtale p).map R.source)
        ((forgetToProEtale p).map R.target))⟩
  exact Sheaf.mono_of_isLocallyInjective _

open MathlibExt.RingTheory.CompleteHuberPairModels

-- A quotient section which lifts over an affine perfectoid `U` lifts over a pro-étale map whose
-- image contains that of `U`.
private lemma exists_proEtale_lift (R : Relation p) {P U : Affine p}
    (s : affineSheaf p P ⟶ Relation.quotient p R) (g : U ⟶ P) (x : affineSheaf p U ⟶ R.X.sheaf)
    (hx : x ≫ quotientAtlas p R = affineMap p g ≫ s) :
    ∃ (T : Affine p) (f : T ⟶ P) (y : affineSheaf p T ⟶ R.X.sheaf), IsProEtale p f ∧
      Set.range (spaceMap p g) ⊆ Set.range (spaceMap p f) ∧
      y ≫ quotientAtlas p R = affineMap p f ≫ s := by
  obtain ⟨Y, B, Q, j, k, hQ, hk⟩ := exists_pointProduct U
  obtain ⟨T, h, f, hf, hp, hs, he, hc⟩ := hQ.exists_hull (k ≫ g)
  let z := affineMap p k ≫ x
  have hz : z ≫ quotientAtlas p R = affineMap p h ≫ affineMap p f ≫ s := by
    rw [Category.assoc, hx, ← Category.assoc, ← Category.assoc, ← affineMap_comp,
      ← affineMap_comp, hf]
  obtain ⟨y, hy⟩ := descend_of_points R.X h hs (affineSections p z) fun M m hm q₁ q₂ hq ↦ by
    obtain ⟨L, l, i, u₁, u₂, hl, hL, rfl, rfl, -⟩ := hQ.exists_component hm q₁ q₂ fun e hee ↦ by
      obtain ⟨a, rfl⟩ := he e hee
      exact congrArg (fun q : M ⟶ T ↦ q.hom a) hq
    obtain ⟨h₁, h₂⟩ := hc L l hl i
    have := lift_eq_of_comp_eq R hl hL (i ≫ h) h₁ h₂ (affineMap p f ≫ s) (affineMap p i ≫ z)
      (by rw [Category.assoc, hz, affineMap_comp, Category.assoc]) hm u₁ u₂
      (by simpa only [Category.assoc] using hq)
    rw [← affineSections_precomp, ← affineSections_precomp, affineMap_comp, affineMap_comp,
      Category.assoc, Category.assoc, this]
  have hy' : affineMap p h ≫ (affineSections p).symm y = z := by
    apply (affineSections p).injective
    rw [affineSections_precomp, Equiv.apply_symm_apply, hy]
  refine ⟨T, f, (affineSections p).symm y, hp, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := hk u
    exact ⟨spaceMap p h q, congrArg (fun r : Q ⟶ P ↦ spaceMap p r q) hf⟩
  · apply (affineSections p).injective
    have hY := (isSheaf_iff_isSheaf_of_type _ _).1 (Relation.quotient p R).property
    refine (hY _ (cover_mem p T _ _ (isVCover_of_surjective h hs))).isSeparatedFor.ext ?_
    rintro V v ⟨W, v', _, ⟨_⟩, rfl⟩
    rw [← affineSections_precomp, ← affineSections_precomp, affineMap_comp, Category.assoc,
      Category.assoc, ← hz, ← hy', Category.assoc]

-- The v-quotient map of the relation is locally surjective for the pro-étale topology: every
-- section of the v-quotient lifts to `X` on a pro-étale cover.
private theorem quotientAtlas_isLocallySurjective (R : Relation p) :
    Sheaf.IsLocallySurjective ((forgetToProEtale p).map (quotientAtlas p R)) := by
  constructor
  intro P s
  let b : affineSheaf p P ⟶ Relation.quotient p R := (affineSections p).symm s
  have hb : affineSections p b = s := Equiv.apply_symm_apply _ _
  have : Sheaf.IsLocallySurjective (quotientAtlas p R) :=
    (Sheaf.isLocallySurjective_iff_epi (coequalizer.π R.source R.target)).2 inferInstance
  obtain ⟨I, _, U, g, hg, hc⟩ : FiniteOnPoints p
      (Presheaf.imageSieve (quotientAtlas p R).hom (affineSections p b)) :=
    finiteOnPoints_of_mem p
      (Presheaf.imageSieve_mem (topology p) (quotientAtlas p R).hom (affineSections p b))
  have hl (i : I) : ∃ x : affineSheaf p (U i) ⟶ R.X.sheaf,
      x ≫ quotientAtlas p R = affineMap p (g i) ≫ b := by
    obtain ⟨z, hz⟩ := hg i
    refine ⟨(affineSections p).symm z, (affineSections p).injective ?_⟩
    rw [affineSections_comp, affineSections_precomp, Equiv.apply_symm_apply]
    exact hz
  choose x hx using hl
  choose T f y hp hr hy using fun i ↦ exists_proEtale_lift p R b (g i) (x i) (hx i)
  have hv : IsVCover p P T f := isVCover_of_finite p T f fun t ↦ by
    obtain ⟨i, u, rfl⟩ := hc t
    exact ⟨i, hr i ⟨u, rfl⟩⟩
  have hm : Sieve.ofArrows T f ∈ proEtaleTopology p P := by
    rw [proEtaleTopology, GrothendieckTopology.mem_sInf]
    exact fun J hJ ↦ hJ I P T f hp hv
  refine (proEtaleTopology p).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  refine ⟨affineSections p (y i), ?_⟩
  exact ((congrArg (affineSections p) (hy i)).trans (affineSections_precomp p (f i) b)).trans
    (congrArg ((Relation.quotient p R).obj.map (f i).op) hb)

-- The quotient comparison is an epimorphism of pro-étale sheaves.
private theorem quotientComparison_epi (R : Relation p) : Epi (quotientComparison p R) :=
  have := (Sheaf.isLocallySurjective_iff_epi _).1 (quotientAtlas_isLocallySurjective p R)
  epi_of_epi_fac (π_quotientComparison p R)

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

namespace WantedExt.AlgebraicGeometry.PerfectoidVDescent

open CategoryTheory
open MathlibExt.AlgebraicGeometry.PerfectoidDiamondModels
open MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

/-- Let $p$ be a prime and $R \rightrightarrows X$ a representable pro-étale equivalence relation of
perfectoid spaces of characteristic $p$ (`Relation p`). Then the canonical map from the quotient of
$X$ by $R$ in pro-étale sheaves to the v-sheaf quotient, regarded as a pro-étale sheaf, is an
isomorphism. -/
theorem quotientComparisonIsIso
    (p : ℕ) [Fact p.Prime] (R : Relation p) :
    IsIso (quotientComparison p R) := by
  have := quotientComparison_mono p R
  have := quotientComparison_epi p R
  exact isIso_of_mono_of_epi _

end WantedExt.AlgebraicGeometry.PerfectoidVDescent
