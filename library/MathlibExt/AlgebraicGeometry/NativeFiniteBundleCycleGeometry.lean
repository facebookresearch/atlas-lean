/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteBundleCycleRealization
import MathlibExt.AlgebraicGeometry.IdealSheaf.ReducedImage
import MathlibExt.AlgebraicGeometry.IsFiniteOfComp
import MathlibExt.AlgebraicGeometry.SplitBundleTotalSpace

/-!
# Generic images of finite relative cycles in framed bundles

The original integral support stays integral after base change to the complementary
bundle. Its image under the whole frame therefore gives a single integral support,
finite over a connected component of the complementary total space.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open NisnevichTransferModels MotivicStandardSchemes MotivicBundleModels FiniteBundleCycleRealization

private lemma noetherianSource {W B : Scheme.{0}} (f : W ⟶ B) [IsFinite f] [IsNoetherian B] :
    IsNoetherian W := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  exact _root_.AlgebraicGeometry.IsNoetherian.mk

private lemma component_range {Z T B : Scheme.{0}} (b : Z ⟶ B) (p : T ⟶ B)
    [PreconnectedSpace ↥(pullback b p)] [Nonempty ↥(pullback b p)]
    (h : ∃ x, Set.range b = connectedComponent x) :
    ∃ u, Set.range (pullback.snd b p) = connectedComponent u := by
  obtain ⟨x, hx⟩ := h
  let t := pullback.snd b p
  obtain ⟨w⟩ := (inferInstance : Nonempty ↥(pullback b p))
  refine ⟨t w, Set.Subset.antisymm
    ((isPreconnected_range t.continuous).subset_connectedComponent ⟨w, rfl⟩) ?_⟩
  have hr : Set.range t = p ⁻¹' connectedComponent x := by
    rw [← hx]
    exact Scheme.Pullback.range_snd _ _
  have hw : p (t w) ∈ connectedComponent x := hr.subset (Set.mem_range_self w)
  rw [hr, connectedComponent_eq hw]
  exact Set.image_subset_iff.mp (p.continuous.image_connectedComponent_subset _)

private lemma represented_image {k : Type} [Field k] {U Y : SmoothScheme k} {W : Scheme.{0}}
    [IsIntegral W] (F : W ⟶ productScheme U Y) [IsFinite F]
    [IsFinite (F ≫ pullback.fst U.scheme.hom Y.scheme.hom)]
    (hc : ∃ u, Set.range (F ≫ pullback.fst U.scheme.hom Y.scheme.hom) = connectedComponent u)
    (w : irreducibleComponents W) : Nonempty (SupportPresentation U Y
      ⟨closure {F w.2.1.genericPoint}, isClosed_closure⟩) := by
  let p := pullback.fst U.scheme.hom Y.scheme.hom
  have := F.toImage.surjective.irreducibleSpace F.toImage.continuous
  have : IsIntegral F.image := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsFinite (F.toImage ≫ F.imageι ≫ p) := by rw [F.toImage_imageι_assoc]; infer_instance
  have := IsFinite.of_comp_of_surjective F.toImage (F.imageι ≫ p)
  have := noetherianSource (F.imageι ≫ p)
  refine ⟨{ scheme := F.image, inclusion := F.imageι, support_eq := ?_, component := ?_ }⟩
  · have hw : w.val = Set.univ := by simpa [irreducibleComponents_eq_singleton] using w.property
    have hg := w.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ w.2)
    change Set.range F.imageι = closure {F w.2.1.genericPoint}
    rw [F.range_imageι, (hg.image F.continuous).def, hw, Set.image_univ]
  · obtain ⟨u, hu⟩ := hc
    refine ⟨u, ?_⟩
    rw [← hu, ← F.toImage_imageι_assoc]
    change _ = Set.range ((F.imageι ≫ p) ∘ F.toImage)
    rw [Set.range_comp, Set.range_eq_univ.mpr F.toImage.surjective, Set.image_univ]

/-- Construct the actual finite generic-image cycle of the original support and whole frame. -/
public def native_finite_bundle_cycle_geometry (k : Type) [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (P : SmoothProductSystem k) (A : StandardSchemes P)
    (X : SmoothScheme k) (M L : X.scheme.left.Modules) (d e n : ℕ)
    (G : BundleGeometry X M d) (G_L : BundleGeometry X L e)
    (G_S : BundleGeometry X (M ⊞ L) n)
    (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin n))
    (z : G.RelativeGenerator) : CycleGeometry A G G_L G_S φ z := by
  have : IsFinite (relativeBase G z) := z.val.presentation.finite
  have integral : IsIntegral (cycleScheme G G_L z) :=
    G_L.total.isIntegral_pullback_of_split G_L.totalIso (relativeBase G z)
      (biprod.inr ≫ φ.hom) (φ.inv ≫ (biprod.snd : M ⊞ L ⟶ L)) (by simp)
  let F := cycleProjection A G G_L G_S φ z
  let p := pullback.fst G_L.smoothTotal.scheme.hom (A.affine n).scheme.hom
  have hf : F ≫ p = pullback.snd (relativeBase G z) G_L.projection.left := pullback.lift_fst ..
  have : IsFinite (F ≫ p) := by rw [hf]; infer_instance
  have := IsFinite.of_comp F p
  have hc : ∃ u, Set.range (F ≫ p) = connectedComponent u := by
    rw [hf]
    unfold cycleScheme at integral
    exact component_range _ _ z.val.presentation.component
  refine
    { noetherian := noetherianSource (F ≫ p)
      finite := ‹IsFinite F›
      finiteLength := ?_
      image := fun w ↦ ⟨⟨closure {F w.2.1.genericPoint}, isClosed_closure⟩,
        represented_image (U := G_L.smoothTotal) (Y := A.affine n) F hc w⟩
      image_eq := fun _ ↦ rfl }
  intro w
  have hg := w.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ w.2)
  let := (isField_stalk_of_closure_mem_irreducibleComponents (cycleScheme G G_L z)
    w.2.1.genericPoint (by rw [hg.def]; exact w.2)).toField
  rw [Module.length_eq_one]
  exact ENat.one_ne_top

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
