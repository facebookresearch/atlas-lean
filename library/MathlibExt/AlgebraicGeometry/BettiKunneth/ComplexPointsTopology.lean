/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiKunneth.TopologicalKunneth
public import MathlibExt.AlgebraicGeometry.BettiMotiveRealization
public import MathlibExt.AlgebraicGeometry.SmoothAffineAnalyticRealization
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local coordinates and fibre sections on complex points

An open immersion of complex schemes induces an open embedding on complex points
(`isOpenEmbedding_spaceMap`). With the holomorphic charts of smooth affine schemes, this gives local
coordinates in `ℝ ^ (2 * d)` on the complex points of a smooth scheme of relative dimension `d`
(`exists_local_coordinates`). For the product of two smooth projective varieties, a complex point
`q` of the second factor gives the closed section `x ↦ (x, q)` of the first projection, whose range
is the fibre of the second projection over `q` (`hasFibreSections`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BettiKunneth

open _root_.CategoryTheory _root_.CategoryTheory.Limits TopologicalSpace Topology
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.BettiMotiveRealization

/-- The image of the map on complex points induced by an open immersion consists of the complex
points of its image. -/
theorem range_spaceMap {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [IsOpenImmersion f.left] :
    Set.range (spaceMap f) = {p : space Y | p.Mem f.left.opensRange} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (ComplexPoints.schemePoint_mem_iff _ _).mp ⟨q.schemePoint, rfl⟩
  · intro hp
    let l := IsOpenImmersion.lift f.left p.hom (by
      rintro _ ⟨t, rfl⟩
      exact (ComplexPoints.mem_iff t).mp hp)
    have hl : l ≫ f.left = p.hom := IsOpenImmersion.lift_fac _ _ _
    exact ⟨⟨l, by rw [← f.w, ← Category.assoc, hl, p.hom_comp]⟩, ComplexPoints.ext hl⟩

/-- An open immersion of complex schemes induces an open embedding on complex points. -/
theorem isOpenEmbedding_spaceMap {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y)
    [IsOpenImmersion f.left] : IsOpenEmbedding (spaceMap f) := by
  have hinj : Function.Injective (spaceMap f) := fun p q h =>
    ComplexPoints.ext ((cancel_mono f.left).mp (congrArg ComplexPoints.hom h))
  refine ⟨⟨⟨le_antisymm (spaceMap f).hom.continuous.le_induced ?_⟩, hinj⟩, ?_⟩
  · refine le_generateFrom ?_
    rintro _ ⟨U, s, V, hV, rfl⟩
    have he := f.left.preimage_image_eq U
    let t := (f.left.appIso U).inv s
    have eqs : f.left.app (f.left ''ᵁ U) t = X.left.presheaf.map (homOfLE he.le).op s :=
      congrArg (fun k : Γ(X.left, U) ⟶ Γ(X.left, f.left ⁻¹ᵁ f.left ''ᵁ U) => k s)
        (f.left.appIso_inv_app U)
    have hm (p : space X) : (spaceMap f p).Mem (f.left ''ᵁ U) ↔ p.Mem U := by
      change p.Mem (f.left ⁻¹ᵁ f.left ''ᵁ U) ↔ p.Mem U
      rw [he]
    have hv (p : space X) (hp : (spaceMap f p).Mem (f.left ''ᵁ U)) :
        ComplexPoints.eval t (spaceMap f p) hp = ComplexPoints.eval s p ((hm p).mp hp) :=
      (ComplexPoints.eval_map_point f.left f.w t p hp).trans
        ((congrArg (fun a : Γ(X.left, f.left ⁻¹ᵁ f.left ''ᵁ U) => ComplexPoints.eval a p hp)
          eqs).trans (ComplexPoints.eval_map he.le s p hp))
    refine ⟨_, ComplexPoints.isOpen_basicSet (y := Y.hom) (f.left ''ᵁ U) t hV, ?_⟩
    ext p
    exact ⟨fun ⟨hp, h⟩ => ⟨(hm p).mp hp, hv p hp ▸ h⟩,
      fun ⟨hp, h⟩ => ⟨(hm p).mpr hp, (hv p _).symm ▸ h⟩⟩
  · rw [range_spaceMap]
    exact ComplexPoints.isOpen_setOf_mem _

/-- Every complex point of a smooth complex scheme of relative dimension `d` has an open
neighbourhood with an injective continuous map to `ℝ ^ (2 * d)`. -/
theorem exists_local_coordinates (X : ComplexScheme) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (z : space X) :
    ∃ O : Opens (space X), z ∈ O ∧ ∃ φ : C(O, Fin (2 * d) → ℝ), Function.Injective φ := by
  obtain ⟨U, hU, hz, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.left.Opens)) (x := z.schemePoint) trivial
  let XU : ComplexScheme := Over.mk (U.ι ≫ X.hom)
  let f : XU ⟶ X := Over.homMk U.ι rfl
  have : IsAffine XU.left := hU
  have : SmoothOfRelativeDimension d XU.hom := by
    have h : SmoothOfRelativeDimension (0 + d) (U.ι ≫ X.hom) := inferInstance
    rwa [zero_add] at h
  have : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion U.ι)
  have he := isOpenEmbedding_spaceMap f
  obtain ⟨z', rfl⟩ : z ∈ Set.range (spaceMap f) := by
    rw [range_spaceMap]
    refine (ComplexPoints.schemePoint_mem_iff z _).mp ?_
    change z.schemePoint ∈ U.ι.opensRange
    rwa [Scheme.Opens.opensRange_ι]
  let a := (WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted.smoothAffineAnalyticRealization
    XU d).1
  let c := chartAt (AnalyticRealization.CoordinateSpace d) z'
  let ρ : AnalyticRealization.CoordinateSpace d ≃L[ℝ] (Fin (2 * d) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_real_of_complex]
      simp)
  let O : Opens (space X) := ⟨spaceMap f '' c.source, he.isOpenMap _ c.open_source⟩
  let g : O → space XU := fun p => he.isEmbedding.toHomeomorph.symm
    ⟨p, Set.image_subset_range _ _ p.2⟩
  have hg : Continuous g := by fun_prop
  have hfg (p : O) : spaceMap f (g p) = p :=
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hgs (p : O) : g p ∈ c.source := by
    obtain ⟨q, hq, hqp⟩ := p.2
    rwa [← he.injective (hqp.trans (hfg p).symm)]
  refine ⟨O, ⟨z', mem_chart_source _ z', rfl⟩, ⟨fun p => ρ (c (g p)), ?_⟩, ?_⟩
  · exact ρ.continuous.comp (c.continuousOn.comp_continuous hg hgs)
  · intro p q h
    have h1 := c.injOn (hgs p) (hgs q) (ρ.injective h)
    exact Subtype.ext ((hfg p).symm.trans ((congrArg (spaceMap f) h1).trans (hfg q)))

/-- The section `x ↦ (x, q)` of the first projection given by a complex point `q` of the second
factor. -/
private def sectionAt (X Y : SmoothObject) (q : space Y.scheme) : X.scheme ⟶ product X Y :=
  Over.homMk (pullback.lift (𝟙 _) (X.scheme.hom ≫ q.hom) (by
    rw [Category.id_comp, Category.assoc, q.hom_comp, Category.comp_id])) (by simp [product])

/-- On complex points, the two projections of the product of two smooth projective complex varieties
satisfy `HasFibreSections` as soon as the product is Hausdorff: every complex point `q` of the
second factor gives the closed section `x ↦ (x, q)` of the first projection, whose range is the
fibre over `q`. -/
theorem hasFibreSections (X Y : SmoothObject) [T2Space (space (product X Y))] :
    HasFibreSections (spaceMap (firstProjection X Y)) (spaceMap (secondProjection X Y)) where
  exists_section q := by
    have h1 : sectionAt X Y q ≫ firstProjection X Y = 𝟙 X.scheme := by
      ext1
      exact pullback.lift_fst _ _ _
    have h2 : spaceMap (sectionAt X Y q) ≫ spaceMap (firstProjection X Y) = 𝟙 _ :=
      (functor.map_comp (sectionAt X Y q) (firstProjection X Y)).symm.trans
        ((congrArg functor.map h1).trans (functor.map_id X.scheme))
    refine ⟨spaceMap (sectionAt X Y q), h2, ?_, ?_⟩
    · exact Function.LeftInverse.isClosedEmbedding (fun x => ConcreteCategory.congr_hom h2 x)
        (spaceMap (firstProjection X Y)).hom.continuous (spaceMap (sectionAt X Y q)).hom.continuous
    · ext p
      constructor
      · rintro ⟨x, rfl⟩
        refine ComplexPoints.ext ?_
        change (ComplexPoints.hom x ≫ pullback.lift _ _ _) ≫
          pullback.snd X.scheme.hom Y.scheme.hom = q.hom
        rw [Category.assoc, pullback.lift_snd, reassoc_of% (ComplexPoints.hom_comp x)]
      · intro hp
        have key (P : Spec (.of ℂ) ⟶ pullback X.scheme.hom Y.scheme.hom)
            (h₁ : P ≫ pullback.snd _ _ = q.hom) (h₂ : P ≫ pullback.fst _ _ ≫ X.scheme.hom = 𝟙 _)
            (h : 𝟙 _ ≫ X.scheme.hom = (X.scheme.hom ≫ q.hom) ≫ Y.scheme.hom) :
            (P ≫ pullback.fst _ _) ≫ pullback.lift (𝟙 _) (X.scheme.hom ≫ q.hom) h = P := by
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id]
          · rw [Category.assoc, Category.assoc, pullback.lift_snd, h₁, reassoc_of% h₂]
        exact ⟨spaceMap (firstProjection X Y) p,
          ComplexPoints.ext (key p.hom (congrArg ComplexPoints.hom hp) p.hom_comp _)⟩

end MathlibExt.AlgebraicGeometry.BettiKunneth
