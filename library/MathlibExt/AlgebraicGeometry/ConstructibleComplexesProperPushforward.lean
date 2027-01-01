/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import MathlibExt.AlgebraicGeometry.ConstructibleComplexes
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleScalarExtension
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.DirectImage
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.FlasqueSections
import MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal.Stratification
import MathlibExt.Topology.Sheaves.ExactNearCompact

/-!
# Proper direct image of bounded constructible complexes

`constructible_proper_pushforward`: let `f : X ⟶ Y` be a proper morphism of complex varieties and
`K` a bounded-below complex of sheaves of `k`-vector spaces on `X(ℂ)`. If `K` is a bounded
algebraically constructible complex, then so is its derived direct image `Rf_* K` on `Y(ℂ)`.

Bounded constructible complexes are defined in `MathlibExt.AlgebraicGeometry.PerverseSheaves` and
the derived direct image in `MathlibExt.AlgebraicGeometry.ConstructibleComplexes`, which list
references.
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

/-- The derived direct image of an object of the bounded-below derived category is computed on a
complex of injective objects. -/
private theorem exists_injective_complex {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D)
    [F.Additive] (K : DerivedCategory.Plus C) :
    ∃ J : CochainComplex C ℤ, (∀ j, Injective (J.X j)) ∧
      Nonempty (DerivedCategory.Plus.ι.obj K ≅ DerivedCategory.Q.obj J) ∧
      Nonempty (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj K) ≅
        DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj J)) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).mp hn
  obtain ⟨L, -, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  let L' := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  let i : F.rightDerivedFunctorPlus.obj K ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L') :=
    F.rightDerivedFunctorPlus.mapIso e.symm ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app L')).symm
  exact ⟨L'.obj, fun j ↦ inferInstanceAs (Injective (L.obj.X j).obj),
    ⟨DerivedCategory.Plus.ι.mapIso e.symm⟩, ⟨DerivedCategory.Plus.ι.mapIso i⟩⟩

/-- The cohomology of an object of the derived category represented by a complex. -/
private def homologyIso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K : DerivedCategory C} {J : CochainComplex C ℤ} (e : K ≅ DerivedCategory.Q.obj J) (j : ℤ) :
    (DerivedCategory.homologyFunctor _ j).obj K ≅ J.homology j :=
  (DerivedCategory.homologyFunctor _ j).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ j).app J

end Helpers

open MathlibExt.AlgebraicGeometry.ComplexPointsTopology in
open MathlibExt.AlgebraicGeometry.ConstructibleDirectImage.Internal in
/-- Proper algebraic direct image preserves bounded constructibility. -/
public theorem constructible_proper_pushforward (k : Type) [Field k]
    (X Y : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y] (f : X ⟶ Y)
    [IsProper f.left] (K : DerivedCategory.Plus (CoefficientSheaf k (space X)))
    (hK : ConstructibleComplexes.boundedConstructible k X
      (DerivedCategory.Plus.ι.obj K)) :
    ConstructibleComplexes.boundedConstructible k Y ((derivedPushforwardPlus k f).obj K) := by
  have := t2Space_space X
  have := t2Space_space Y
  have := locallyCompactSpace_space X
  have := locallyCompactSpace_space Y
  obtain ⟨⟨a, b, hb⟩, S, hS⟩ := hK
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} k) (spaceMap f)
  obtain ⟨J, hJ, ⟨e⟩, ⟨e'⟩⟩ := exists_injective_complex F K
  have hflasque (j : ℤ) : (J.X j).IsFlasque :=
    have := hJ j
    MathlibExt.Topology.Sheaves.isFlasque_of_injective _
  have hf := isProperMap_spaceMap f
  -- the compactly supported sections of `J` are constructible along the strata of `X`
  have hX : StratConst (ofFlasque J) b := by
    refine ⟨vanishAt_ofFlasque J fun j hj ↦ (hb j (Or.inr hj)).of_iso (homologyIso e j).symm,
      fun ξ ↦ ?_⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (S.cover.ge (Set.mem_univ ξ))
    let i := S.inclusion s
    have key := (locConst_ofFlasque_iff J (spaceMap i) (isEmbedding_spaceMap i)).mpr fun j ↦
      localSystem_of_iso k _ _ _ ((TopCat.Sheaf.pullback (ModuleCat.{0} k)
        (spaceMap i)).mapIso (homologyIso e j)) (hS s j)
    refine ⟨Set.range i.left, (S.immersion s).isLocallyClosed_range, hs, ?_⟩
    rw [range_spaceMap] at key
    intro x hx
    obtain ⟨t, rfl⟩ := (range_spaceMap i).ge hx
    exact key t
  obtain ⟨c, hY⟩ := hX.map f
  constructor
  · obtain ⟨n, hn⟩ := (F.rightDerivedFunctorPlus.obj K).property
    refine ⟨n, c, fun j hj ↦ hj.elim (fun hj ↦ ?_) fun hj ↦ ?_⟩
    · have : DerivedCategory.IsGE ((derivedPushforwardPlus k f).obj K) n := hn
      exact DerivedCategory.isZero_of_isGE _ n j hj
    · exact (isZero_homology_of_vanishAt_map J (spaceMap f) hf hY.vanishAt j hj).of_iso
        (homologyIso e' j)
  · -- refine the neighbourhoods given by `hY` to a smooth stratification of `Y`
    obtain ⟨R, hR⟩ := exists_stratification_of_forall_isLocallyClosed
      (P := fun T ↦ ∀ y ∈ overPts T, ((ofFlasque J).map (spaceMap f)
        (spaceMap f).hom.continuous).LocConst (overPts T) y)
      (fun T T' hT h y hy ↦ (h y (overPts_mono hT hy)).mono (overPts_mono hT)) hY.locConst
    refine ⟨R, fun s j ↦ ?_⟩
    let i := R.inclusion s
    refine localSystem_of_iso k _ _ _ ((TopCat.Sheaf.pullback (ModuleCat.{0} k)
      (spaceMap i)).mapIso (homologyIso e' j).symm) ?_
    refine (locConst_map_ofFlasque_iff J (spaceMap f) hf (spaceMap i)
      (isEmbedding_spaceMap i)).mp (fun t ↦ ?_) j
    rw [range_spaceMap]
    exact hR s _ ((range_spaceMap i).le ⟨t, rfl⟩)

end WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted
