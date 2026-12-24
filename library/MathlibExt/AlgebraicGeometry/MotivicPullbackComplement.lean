/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
import MathlibExt.AlgebraicGeometry.MotivicSubbundleComplement
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The nonzero complement of a pulled-back bundle

For a morphism of smooth schemes and a bundle on the target, the canonical map from the
pulled-back total space restricts to a map between the complements of the zero sections.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels MotivicBundleModels
open GeneralMotivicBundleFrameMaps GenericSectionMaps

section

variable {k : Type} [Field k] {X Y : SmoothScheme k} (f : X ⟶ Y) {M : Y.scheme.left.Modules}
  {d : ℕ} (G : BundleGeometry Y M d)
  (H : BundleGeometry X ((Scheme.Modules.pullback f.left).obj M) d)

private lemma topSectionHom_app {S : Scheme.{0}} {L N : S.Modules} (c : L ⟶ N) (s : Γ(L, ⊤)) :
    topSectionHom S N (c.app ⊤ s) = topSectionHom S L s ≫ c := by
  apply (Function.LeftInverse.injective (sectionHom_homSection (Over.mk S.toSpecΓ) _))
  rw [topSectionHom, homSection_sectionHom]
  exact congrArg (c.app ⊤) (homSection_sectionHom (Over.mk S.toSpecΓ) L s).symm

private lemma pullback_reflect_zero {T : Scheme.{0}} (g : T ⟶ H.total.total)
    (b : T ⟶ Y.scheme.left) (h : g ≫ moduleTotalMap H G f (𝟙 _) = b ≫ G.total.zero) :
    g = (g ≫ H.total.projection) ≫ H.total.zero := by
  let p := H.total.projection
  let c := (Scheme.Modules.pullback p).map (𝟙 ((Scheme.Modules.pullback f.left).obj M)) ≫
    (Scheme.Modules.pullbackComp p f.left).hom.app M
  have ht := taut_zero G.total b
  rw [← h, zero_on_comp] at ht
  have hs := (taut_lift G.total (p ≫ f.left) (c.app ⊤ H.total.universalSection)
    (Scheme.Modules.pullback g)).mpr ht
  apply factor_zero
  rwa [topSectionHom_app, Functor.map_comp, comp_eq_zero_iff_of_mono] at hs

private lemma pullback_complement_range :
    Set.range (H.complementInclusion.left ≫ (moduleSmoothMap H G f (𝟙 _)).left) ⊆
      Set.range G.complementInclusion.left := by
  rw [G.complement_eq, Set.subset_compl_iff_disjoint_right, ← Scheme.isEmpty_pullback_iff]
  let m := H.complementInclusion.left ≫ (moduleSmoothMap H G f (𝟙 _)).left
  let z := G.total.zero ≫ G.totalIso.inv
  let u := pullback.fst m z ≫ H.complementInclusion.left
  let g := u ≫ H.totalIso.hom
  have h : g ≫ moduleTotalMap H G f (𝟙 _) = pullback.snd m z ≫ G.total.zero := by
    apply (cancel_mono G.totalIso.inv).mp
    simpa only [g, u, m, z, moduleSmoothMap, Over.homMk_left, Category.assoc] using
      pullback.condition (f := m) (g := z)
  have hu : u = (g ≫ H.total.projection) ≫ H.total.zero ≫ H.totalIso.inv := by
    rw [← Category.assoc, ← pullback_reflect_zero f G H g _ h]
    simp [g]
  refine ⟨fun t ↦ ?_⟩
  have hn : u t ∈ Set.range H.complementInclusion.left := Set.mem_range_self _
  rw [H.complement_eq] at hn
  exact hn ⟨(g ≫ H.total.projection) t, congrArg (fun a ↦ a t) hu.symm⟩

end

/-- The original section map on a pulled-back bundle preserves the nonzero complement. -/
public def native_pullback_complement (k : Type) [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (X Y : SmoothScheme k) (f : X ⟶ Y) (M : Y.scheme.left.Modules) (d : ℕ)
    (G : BundleGeometry Y M d)
    (H : BundleGeometry X ((Scheme.Modules.pullback f.left).obj M) d) :
    ComplementMap H G f (𝟙 _) := by
  let m := H.complementInclusion ≫ moduleSmoothMap H G f (𝟙 _)
  let j := G.complementInclusion
  have h := IsOpenImmersion.lift_fac j.left m.left (pullback_complement_range f G H)
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left m.left _) ?_, Over.OverMorphism.ext h.symm⟩
  rw [← Over.w j, ← Category.assoc, h, Over.w]

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
