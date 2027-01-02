/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import MathlibExt.AlgebraicGeometry.Modules.Monoidal
public import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.UniversalBundleObstruction

@[expose] public noncomputable section

/-!
# Symmetries of a family and its classifying map
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.MathlibExt.AlgebraicGeometry.StableBundleModuli

universe u

-- Family pullbacks compose.
private def familyPullbackComp {S : Scheme.{u}} (A D T T' : Over S) (P : (prod A D).left.Modules)
    (f : T ⟶ D) (g : T' ⟶ T) :
    familyPullback A D T' P (g ≫ f) ≅ familyPullback A T T' (familyPullback A D T P f) g :=
  (Scheme.Modules.pullbackCongr (by rw [← Over.comp_left, prod.map_map, Category.comp_id])).app P
    ≪≫ ((Scheme.Modules.pullbackComp (prod.map (𝟙 A) g).left (prod.map (𝟙 A) f).left).app P).symm

-- Base twists are compatible with pullback along a map of parameter schemes.
private theorem IsBaseTwist.familyPullback
    {k : Type u} [Field k] {C T T' : Over (Spec (.of k))}
    {E F : (prod C T).left.Modules} (h : IsBaseTwist C T E F) (g : T' ⟶ T) :
    IsBaseTwist C T' (AlgebraicLineBundleFamilies.familyPullback C T T' E g)
      (AlgebraicLineBundleFamilies.familyPullback C T T' F g) := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  refine ⟨(Scheme.Modules.pullback g.left).obj L, hL.pullback g.left, ⟨?_⟩⟩
  let q := (prod.map (𝟙 C) g).left
  let P := (Scheme.Modules.pullback (prod.snd : prod C T ⟶ T).left).obj L
  have hq : q ≫ (prod.snd : prod C T ⟶ T).left = (prod.snd : prod C T' ⟶ T').left ≫ g.left := by
    rw [← Over.comp_left, ← Over.comp_left, prod.map_snd]
  let j : (Scheme.Modules.pullback (prod.snd : prod C T' ⟶ T').left).obj
      ((Scheme.Modules.pullback g.left).obj L) ≅ (Scheme.Modules.pullback q).obj P :=
    (Scheme.Modules.pullbackComp _ _).app L ≪≫
      (Scheme.Modules.pullbackCongr hq.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp q _).app L).symm
  exact _root_.MathlibExt.AlgebraicGeometry.LineBundleTensor.moduleTensorMapIso (Iso.refl _) j ≪≫
    Scheme.Modules.moduleTensorIso _ _ ≪≫
    (Scheme.Modules.pullbackTensorObjIso q E P).symm ≪≫
    (Scheme.Modules.pullback q).mapIso (Scheme.Modules.moduleTensorIso E P).symm ≪≫
    (Scheme.Modules.pullback q).mapIso i

-- Base twists compose with isomorphisms of the target.
private theorem IsBaseTwist.congr_right
    {k : Type u} [Field k] {C T : Over (Spec (.of k))}
    {E F F' : (prod C T).left.Modules} (h : IsBaseTwist C T E F) (e : F ≅ F') :
    IsBaseTwist C T E F' := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact ⟨L, hL, ⟨i ≪≫ e⟩⟩

-- Base twists compose with isomorphisms of the source.
private theorem IsBaseTwist.congr_left
    {k : Type u} [Field k] {C T : Over (Spec (.of k))}
    {E E' F : (prod C T).left.Modules} (h : IsBaseTwist C T E F) (e : E' ≅ E) :
    IsBaseTwist C T E' F := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact ⟨L, hL, ⟨_root_.MathlibExt.AlgebraicGeometry.LineBundleTensor.moduleTensorMapIso e
    (Iso.refl _) ≪≫ i⟩⟩

-- Let `f : T ⟶ M` be the classifying map of a stable family `E` on `C × T` for a global universal
-- stable family over `M`. If `E` is isomorphic to its pullback along an endomorphism `σ` of `T`,
-- then `σ ≫ f = f`.
theorem GlobalUniversalStableFamily.classifyingMap_invariant {k : Type u} [Field k]
    [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProperCurve C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {r : ℕ} {hr : 0 < r} {d : ℤ}
    (G : GlobalUniversalStableFamily C r hr d) {T : Over (Spec (.of k))}
    {E : (prod C T).left.Modules} (hE : IsStableFamily C T r hr d E) (σ : T ⟶ T)
    (e : AlgebraicLineBundleFamilies.familyPullback C T T E σ ≅ E) {f : T ⟶ G.M}
    (hf : IsBaseTwist C T
      (AlgebraicLineBundleFamilies.familyPullback C G.M T G.universalBundle f) E) :
    σ ≫ f = f :=
  (G.universal T E hE).unique
    (IsBaseTwist.congr_left (IsBaseTwist.congr_right (IsBaseTwist.familyPullback hf σ) e)
      (familyPullbackComp C G.M T T G.universalBundle f σ)) hf

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
