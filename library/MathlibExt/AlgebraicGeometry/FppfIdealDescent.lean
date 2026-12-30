/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import MathlibExt.AlgebraicGeometry.FlatImageBaseChange
import MathlibExt.AlgebraicGeometry.IdealSheafOpenCoverGlue
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of ideal sheaves along an fppf surjection

Over an affine base a compact open in the covering scheme still covers the base.
Take the scheme-theoretic image from this smaller open, so that flat base change
applies even if the original morphism is not quasi-compact. Uniqueness after
base change gives compatibility on overlaps.
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y Z : Scheme.{u}}

private lemma ker_of_strongEpi (f : X ⟶ Y) [StrongEpi f] : f.ker = ⊥ := by
  have : StrongEpi (f.toImage ≫ f.imageι) := by rw [Hom.toImage_imageι]; infer_instance
  have := strongEpi_of_strongEpi f.toImage f.imageι
  have := isIso_of_mono_of_strongEpi f.imageι
  exact (ker_subschemeι f.ker).symm.trans (Hom.ker_eq_bot_of_isIso f.imageι)

/-- The scheme-theoretic image of the inverse image of a closed subscheme
under a flat, locally finitely presented surjection is the original closed subscheme. -/
public theorem map_comap_of_fppf (q : X ⟶ Y) [Flat q] [LocallyOfFinitePresentation q]
    [Surjective q] (J : Y.IdealSheafData) : (J.comap q).map q = J := by
  change (pullback.fst q J.subschemeι).ker.map q = _
  rw [map_ker, pullback.condition, Hom.ker_comp, ker_of_strongEpi, map_bot, ker_subschemeι]

private lemma comap_injective (q : X ⟶ Y) [Flat q] [LocallyOfFinitePresentation q]
    [Surjective q] : Function.Injective (fun J : Y.IdealSheafData ↦ J.comap q) :=
  Function.LeftInverse.injective (g := fun I : X.IdealSheafData ↦ I.map q) (map_comap_of_fppf q)

-- Only the map from the smaller cover needs to be quasi-compact.
private lemma comap_map_of_refinement (q : X ⟶ Y) [Flat q] (p : Z ⟶ Y) [Flat p]
    [Surjective p] [LocallyOfFinitePresentation p] [QuasiCompact p]
    (I : X.IdealSheafData) (J : Z.IdealSheafData)
    (h : J.comap (pullback.fst p q) = I.comap (pullback.snd p q)) :
    (J.map p).comap q = I := by
  let v := pullback.fst p q
  let g := pullback.snd p q
  have t : IsPullback (pullback.fst v J.subschemeι ≫ g) (pullback.snd v J.subschemeι)
      q (J.subschemeι ≫ p) :=
    (IsPullback.of_hasPullback v J.subschemeι).paste_horiz (IsPullback.of_hasPullback p q).flip
  calc
    (J.map p).comap q = (J.comap v).map g := by
      change (J.subschemeι ≫ p).ker.comap q = (pullback.fst v J.subschemeι).ker.map g
      rw [← Hom.ker_pullback_fst_of_flat, map_ker,
        ← Hom.ker_comp_of_isIso t.isoPullback.hom (pullback.fst q (J.subschemeι ≫ p)),
        t.isoPullback_hom_fst]
    _ = (I.comap g).map g := congrArg (fun K ↦ K.map g) h
    _ = I := map_comap_of_fppf (pullback.snd p q) I

private lemma exists_comap_of_isAffine [IsAffine Y] (q : X ⟶ Y) [Flat q]
    [LocallyOfFinitePresentation q] [Surjective q] (I : X.IdealSheafData)
    (h : ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ X), a ≫ q = b ≫ q → I.comap a = I.comap b) :
    ∃ J : Y.IdealSheafData, J.comap q = I := by
  obtain ⟨U : X.Opens, hU, e⟩ := q.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    q.continuous (by simp) isOpen_univ isCompact_univ
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : Surjective (U.ι ≫ q) := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := e.ge (Set.mem_univ y)
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨_, comap_map_of_refinement q (U.ι ≫ q) I (I.comap U.ι) ?_⟩
  rw [← comap_comp]
  exact h _ _ (by rw [Category.assoc, pullback.condition])

-- A chart solution has the prescribed pullback on every test scheme over the chart.
private lemma comap_chart (q : X ⟶ Y) (I : X.IdealSheafData) {U : Scheme.{u}} (u : U ⟶ Y)
    (K : U.IdealSheafData) (h : K.comap (pullback.snd q u) = I.comap (pullback.fst q u))
    (a : Z ⟶ U) (b : Z ⟶ Y) (e : a ≫ u = b) :
    (K.comap a).comap (pullback.snd q b) = I.comap (pullback.fst q b) := by
  let t := pullback.lift (pullback.fst q b) (pullback.snd q b ≫ a)
    (show pullback.fst q b ≫ q = (pullback.snd q b ≫ a) ≫ u by
      rw [Category.assoc, e, pullback.condition])
  simpa only [← comap_comp, t, pullback.lift_fst, pullback.lift_snd] using
    congrArg (fun J ↦ J.comap t) h

private lemma le_of_comap_openCover (𝒰 : X.OpenCover) (I J : X.IdealSheafData)
    (h : ∀ i, I.comap (𝒰.f i) ≤ J.comap (𝒰.f i)) : I ≤ J := by
  rw [← J.ker_subschemeι, ← Hom.iInf_ker_openCover_map_comp _ (𝒰.pullback₁ J.subschemeι)]
  apply le_iInf
  intro i
  change I ≤ (pullback.fst J.subschemeι (𝒰.f i) ≫ J.subschemeι).ker
  rw [pullback.condition, ← map_ker, le_map_iff_comap_le]
  apply (h i).trans
  change (pullback.fst (𝒰.f i) J.subschemeι).ker ≤ (pullback.snd J.subschemeι (𝒰.f i)).ker
  rw [← Hom.ker_comp_of_isIso (pullbackSymmetry J.subschemeι (𝒰.f i)).hom,
    pullbackSymmetry_hom_comp_fst]

/-- An ideal sheaf on the source of a flat, locally finitely presented surjection `q`
that has equal inverse images along the two projections of the kernel pair is the
inverse image of a unique ideal sheaf on the target. -/
public theorem existsUnique_comap_eq_of_fppf (q : X ⟶ Y) [Flat q]
    [LocallyOfFinitePresentation q] [Surjective q] (I : X.IdealSheafData)
    (h : I.comap (pullback.fst q q) = I.comap (pullback.snd q q)) :
    ∃! J : Y.IdealSheafData, J.comap q = I := by
  have localSol (i : Y.affineCover.I₀) : ∃ K : (Y.affineCover.X i).IdealSheafData,
      K.comap (pullback.snd q (Y.affineCover.f i)) =
        I.comap (pullback.fst q (Y.affineCover.f i)) := by
    apply exists_comap_of_isAffine
    intro V a b e
    let u := Y.affineCover.f i
    have w : (a ≫ pullback.fst q u) ≫ q = (b ≫ pullback.fst q u) ≫ q := by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, e, Category.assoc]
    simpa only [← comap_comp, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun K ↦ K.comap (pullback.lift _ _ w)) h
  choose K hK using localSol
  obtain ⟨J, hJ⟩ := exists_comap_eq_of_openCover Y.affineCover K (by
    intro i j V a b e
    apply comap_injective (pullback.snd q (b ≫ Y.affineCover.f j))
    exact (comap_chart q I _ _ (hK i) a _ e).trans (comap_chart q I _ _ (hK j) b _ rfl).symm)
  have hloc (i : Y.affineCover.I₀) :
      (J.comap q).comap (pullback.fst q (Y.affineCover.f i)) =
        I.comap (pullback.fst q (Y.affineCover.f i)) := by
    rw [← comap_comp, pullback.condition, comap_comp, hJ, hK]
  have eq : J.comap q = I := le_antisymm
    (le_of_comap_openCover (Y.affineCover.pullback₁ q) _ _ fun i ↦ (hloc i).le)
    (le_of_comap_openCover (Y.affineCover.pullback₁ q) _ _ fun i ↦ (hloc i).ge)
  exact ⟨J, eq, fun _ he ↦ comap_injective q (he.trans eq.symm)⟩

end AlgebraicGeometry.Scheme.IdealSheafData
