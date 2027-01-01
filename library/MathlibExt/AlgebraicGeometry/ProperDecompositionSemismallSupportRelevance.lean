/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProperDecomposition

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import MathlibExt.AlgebraicGeometry.ComplexPointsCohomologicalDimension

/-!
# Relevance of the supports of a semismall direct image

Let `f : X ⟶ Y` be a proper morphism of schemes over `ℂ`, let `Rf_* k_X[d]` be the derived direct
image on complex points of the constant sheaf in degree `-d`
(`ConstructibleComplexes.normalizedDirectImage k X Y f d`), and let `p` be a complex point of `Y`
over which the fibre of `f` has dimension at most `n`.

## Main results

* `MathlibExt.AlgebraicGeometry.ProperDecomposition.isZero_stalk_homology_normalizedDirectImage`: if
  `Y` is separated of finite type over `ℂ`, the stalk at `p` of the cohomology sheaf of
  `Rf_* k_X[d]` in degree `i` is zero whenever `2 * n < i + d`.
* `WantedExt.AlgebraicGeometry.ProperDecompositionWanted.semismall_support_relevance`: the equality
  case of the relevance inequality for the supports of the simple perverse direct summands of
  `Rf_* ℚ_X[d]`.

## References

* M. A. de Cataldo and L. Migliorini, *The decomposition theorem, perverse sheaves and the topology
  of algebraic maps*, https://arxiv.org/abs/0712.0349, Theorem 1.6.1, §§3.3.2 and 4.2
  (not read; unverified).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProperDecomposition

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.Topology _root_.AlgebraicGeometry MathlibExt.Topology.Sheaves
open ComplexAnalytification PerverseSheaves ConstructibleComplexes

attribute [local instance] HasDerivedCategory.standard

/-- Let `F : C ⥤ D` be an additive functor of abelian categories, where `C` has enough injective
objects, and let `A` be an object of `C` placed in degree `n`. There is a complex `I` of injective
objects, exact in all degrees greater than `n`, such that `F(I)` has the cohomology of `RF(A)`. -/
private theorem exists_injective_complex {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D)
    [F.Additive] (A : C) (n : ℤ) :
    ∃ I : CochainComplex C ℤ, (∀ i, Injective (I.X i)) ∧ (∀ i, n < i → I.ExactAt i) ∧
      ∀ i, Nonempty ((DerivedCategory.homologyFunctor D i).obj
        (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor C n).obj A))) ≅
            ((F.mapHomologicalComplex (.up ℤ)).obj I).homology i) := by
  obtain ⟨L, -, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso
    ((DerivedCategory.Plus.singleFunctor C n).obj A) n
  let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  refine ⟨I.obj, fun i ↦ inferInstanceAs (Injective (L.obj.X i).obj), fun i hi ↦ ?_, fun i ↦ ?_⟩
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine (DerivedCategory.Plus.isZero_homology_of_isLE
      ((DerivedCategory.Plus.singleFunctor C n).obj A) n i hi).of_iso ?_
    exact ((DerivedCategory.homologyFunctorFactors C i).app I.obj).symm ≪≫
      (DerivedCategory.Plus.homologyFunctor C i).mapIso e
  · let u := asIso (F.rightDerivedFunctorPlusUnit.app I)
    exact ⟨(DerivedCategory.Plus.homologyFunctor D i).mapIso
      ((F.rightDerivedFunctorPlus.mapIso e).symm ≪≫ u.symm) ≪≫
        (DerivedCategory.homologyFunctorFactors D i).app
          ((F.mapHomologicalComplex (.up ℤ)).obj I.obj)⟩

/-- **Vanishing of the stalks of a proper direct image.** Let `Y` be a separated scheme of finite
type over `ℂ`, `f : X ⟶ Y` a proper morphism of schemes over `ℂ` and `k` a field. Let `Rf_* k_X[d]`
be the derived direct image on complex points, with the analytic topology, of the constant sheaf
`k_X` placed in degree `-d`. If `p` is a complex point of `Y` over which the fibre of `f` has Krull
dimension at most `n`, then the stalk at `p` of the cohomology sheaf of `Rf_* k_X[d]` in degree `i`
is zero for every integer `i > 2 * n - d`. -/
theorem isZero_stalk_homology_normalizedDirectImage (k : Type) [Field k] (X Y : ComplexScheme)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)
    [IsProper f.left] (d : ℕ) (p : space Y) (n : ℕ)
    (hf : topologicalKrullDim (pointFiber f p) ≤ n) (i : ℤ) (hi : 2 * n < i + d) :
    IsZero (((DerivedCategory.homologyFunctor _ i).obj
      (normalizedDirectImage k X Y f d)).presheaf.stalk p) := by
  have hX : f.left ≫ Y.hom = X.hom := Over.w f
  have : IsSeparated X.hom := by rw [← hX]; infer_instance
  have : LocallyOfFiniteType X.hom := by rw [← hX]; infer_instance
  have : QuasiCompact X.hom := by rw [← hX]; infer_instance
  -- the fibre as a closed subset `T` of `X`, with the fibre of `spaceMap f` as its complex points
  have hp : IsClosedImmersion p.hom := by
    have : IsClosedImmersion (p.hom ≫ Y.hom) := by
      rw [p.hom_comp]
      infer_instance
    exact .of_comp p.hom Y.hom
  have hrange : Set.range (pullback.fst f.left p.hom) = f.left ⁻¹' {p.schemePoint} := by
    have : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    rw [Scheme.Pullback.range_fst]
    congr 1
    ext z
    refine ⟨?_, fun hz ↦ ⟨_, hz.symm⟩⟩
    rintro ⟨x, rfl⟩
    exact congrArg p.hom (Subsingleton.elim _ _)
  have hemb : IsClosedEmbedding (pullback.fst f.left p.hom) :=
    (pullback.fst f.left p.hom).isClosedEmbedding
  let T : Closeds X.left := ⟨Set.range (pullback.fst f.left p.hom), hemb.isClosed_range⟩
  have hT : topologicalKrullDim T ≤ n :=
    hemb.isEmbedding.toHomeomorph.symm.isInducing.topologicalKrullDim_le.trans hf
  have hfib : {q : ComplexPoints X.hom | q.schemePoint ∈ T} = spaceMap f ⁻¹' {p} := by
    ext q
    change q.schemePoint ∈ Set.range (pullback.fst f.left p.hom) ↔ _
    rw [hrange]
    exact ComplexPoints.schemePoint_injective.eq_iff (a := spaceMap f q) (b := p)
  have hprop : IsProperMap (spaceMap f) := ComplexPoints.isProperMap_map f.left f.w
  have hc : IsCompact {q : ComplexPoints X.hom | q.schemePoint ∈ T} := by
    rw [hfib]
    exact hprop.isCompact_preimage isCompact_singleton
  -- compute the direct image by a complex of injective sheaves, which is exact near the fibre
  obtain ⟨I, hI, hex, hiso⟩ := exists_injective_complex
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (spaceMap f))
    ((constantSheaf (Opens.grothendieckTopology (space X)) (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)) (-(d : ℤ))
  obtain ⟨e⟩ := hiso i
  have hnear : ExactNear (I.d (i - 1) i) (I.d i (i + 1)) (spaceMap f ⁻¹' {p}) := by
    rw [← hfib]
    exact exactNear_setOf_schemePoint_mem I
      (fun j ↦ isFlasque_of_injective (I.X j)) hex T hT hc (by omega) rfl (by omega)
  -- take the stalk at `p`
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} k) (spaceMap f)
  let G := TopCat.Sheaf.forget (ModuleCat.{0} k) (space Y) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) p
  let S := I.sc' (i - 1) i (i + 1)
  have hS : IsZero (G.obj (S.map F).homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).mp
      (exact_stalk_pushforward hprop.isClosedMap S p hnear)).of_iso
        ((S.map F).mapHomologyIso G).symm
  exact hS.of_iso (G.mapIso (e ≪≫
    ((F.mapHomologicalComplex (.up ℤ)).obj I).homologyIsoSc' (i - 1) i (i + 1) (by simp)
      (by simp)))

end MathlibExt.AlgebraicGeometry.ProperDecomposition

namespace WantedExt.AlgebraicGeometry.ProperDecompositionWanted

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves ProperDecomposition

attribute [local instance] HasDerivedCategory.standard

/-- A functor that sends an object to a zero object sends its direct summands to zero objects. -/
private theorem isZero_obj_of_isSplitMono {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] (G : C ⥤ D) {A B : C} (a : A ⟶ B) [IsSplitMono a]
    (h : IsZero (G.obj B)) : IsZero (G.obj A) :=
  IsZero.of_mono (G.map a) h

/-- Relevance of the supports of the summands of a semismall direct image: let $X$ and $Y$ be
complex varieties, with the given perverse t-structure on $Y$ (`PerverseSheafTheory Y`), $X$ smooth
of relative dimension $d$ over $ℂ$, $f : X → Y$ proper, and $P$ a simple perverse sheaf on $Y$ that
is a direct summand of $Rf_*\mathbb Q_X[d]$. Let $S$ be a complex variety smooth of relative
dimension $s$ with an immersion $i : S → Y$, and $p$ a complex point of $S$ such that the stalk of
$H^{-s}(P)$ at $i(p)$ is nonzero and the fibre of $f$ over $i(p)$ has dimension $n$. If
$2n + s ≤ d$, then $2n + s = d$. -/
public theorem semismall_support_relevance (X Y : ComplexScheme)
    [IsComplexVariety X] [IsComplexVariety Y] [PerverseSheafTheory Y]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (f : X ⟶ Y) [IsProper f.left]
    (P : PerverseSheaf Y) [Simple P]
    (a : (perverseAmbient Y).obj P ⟶
      ConstructibleComplexes.normalizedDirectImage ℚ X Y f d) [IsSplitMono a]
    (S : ComplexScheme) [IsComplexVariety S] (s n : ℕ)
    [SmoothOfRelativeDimension s S.hom] (i : S ⟶ Y) [IsImmersion i.left]
    (p : space S)
    (hstalk : ¬ IsZero
      (((DerivedCategory.homologyFunctor _ (-(s : ℤ))).obj
        ((perverseAmbient Y).obj P)).presheaf.stalk ((spaceMap i) p)))
    (hfiber : topologicalKrullDim (pointFiber f ((spaceMap i) p)) =
      ((n : ℕ∞) : WithBot ℕ∞))
    (hsemismall : 2 * n + s ≤ d) : 2 * n + s = d := by
  -- If `2 * n + s < d`, the stalk of the direct image vanishes in degree `-s`, and so does the
  -- stalk of its direct summand `P`. This needs `Y` to be a complex variety, but uses neither that
  -- `X` and `S` are smooth complex varieties, nor that `P` is simple, nor that `i` is an immersion.
  by_contra hne
  refine hstalk (isZero_obj_of_isSplitMono
    (DerivedCategory.homologyFunctor (RationalSheaf (space Y)) (-(s : ℤ)) ⋙
      TopCat.Sheaf.forget (ModuleCat.{0} ℚ) (space Y) ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) ((spaceMap i) p)) a ?_)
  exact isZero_stalk_homology_normalizedDirectImage ℚ X Y f d ((spaceMap i) p) n hfiber.le
    (-(s : ℤ)) (by omega)

end WantedExt.AlgebraicGeometry.ProperDecompositionWanted
