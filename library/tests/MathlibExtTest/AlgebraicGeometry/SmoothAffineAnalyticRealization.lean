/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.AlgebraicGeometry.AffineSpace
import MathlibExt.AlgebraicGeometry.SmoothAffineAnalyticRealization
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Geometry.Manifold.Instances.RiemannSphere

/-!
# Tests for smooth affine and proper analytification

For a smooth affine or proper complex scheme of relative dimension `d`, test evaluation on each
scheme open. On the zero-dimensional base test the atlas, and on the affine line test the
overlap of the algebraic coordinate and its reciprocal on the punctured line.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted
open scoped ContDiff Manifold

private abbrev base : ComplexScheme := Over.mk (𝟙 (Spec (.of ℂ)))

example : AnalyticManifold base 0 := by
  let affine : IsAffine base.left := inferInstanceAs (IsAffine (Spec (.of ℂ)))
  let smooth : SmoothOfRelativeDimension 0 base.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of ℂ))))
  exact (smoothAffineAnalyticRealization base 0).1

example (X : ComplexScheme) (d : ℕ) [IsAffine X.left] [SmoothOfRelativeDimension d X.hom]
    (U : X.left.Opens) (g : Γ(X.left, U)) (p : analyticOpen X U) :
    let data := smoothAffineAnalyticRealization X d
    letI _atlas : AnalyticManifold X d := data.1
    (show C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ from
      data.2.regularMap.app (op U) g) p = ComplexPoints.eval g p.1 (mem_analyticOpen.mp p.2) :=
  (smoothAffineAnalyticRealization X d).2.regularMap_eval U g p

open WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

example : AnalyticManifold base 0 := by
  let smooth : SmoothOfRelativeDimension 0 base.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of ℂ))))
  let proper : IsProper base.hom := inferInstanceAs (IsProper (𝟙 (Spec (.of ℂ))))
  exact (smoothProperAnalyticRealization base 0).1

example (X : ComplexScheme) (d : ℕ) [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    (U : X.left.Opens) (g : Γ(X.left, U)) (p : analyticOpen X U) :
    let data := smoothProperAnalyticRealization X d
    letI _atlas : AnalyticManifold X d := data.1
    (show C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ from
      data.2.regularMap.app (op U) g) p = ComplexPoints.eval g p.1 (mem_analyticOpen.mp p.2) :=
  (smoothProperAnalyticRealization X d).2.regularMap_eval U g p

open scoped AlgebraicGeometry

private abbrev line : ComplexScheme := Over.mk (𝔸(Fin 1; Spec (.of ℂ)) ↘ Spec (.of ℂ))
private local instance affineLine : IsAffine line.left :=
  inferInstanceAs (IsAffine 𝔸(Fin 1; Spec (.of ℂ)))
private local instance smoothLine : SmoothOfRelativeDimension 1 line.hom :=
  AffineSpace.smoothOfRelativeDimension_of_card_eq (n := Fin 1) _ (by simp)

private def linePoint (z : ℂ) : ComplexPoints line.hom :=
  ⟨AffineSpace.homOfVector (𝟙 _) (fun _ : Fin 1 => (Scheme.ΓSpecIso (.of ℂ)).inv z),
    AffineSpace.homOfVector_over ..⟩

private local instance lineAtlas : AnalyticManifold line 1 :=
  (smoothAffineAnalyticRealization line 1).1

private abbrev LinePoints := analyticOpen line ⊤
private abbrev coordSection := AffineSpace.coord (Spec (.of ℂ)) (0 : Fin 1)

private def coord : C^∞⟮𝓘(ℂ, CoordinateSpace 1), LinePoints; 𝓘(ℂ), ℂ⟯ :=
  (smoothAffineAnalyticRealization line 1).2.regularMap.app (op ⊤) coordSection

private theorem coord_eq (p : LinePoints) :
    coord p = (Scheme.ΓSpecIso (.of ℂ)).hom (p.1.hom.appTop coordSection) := by
  rw [coord, (smoothAffineAnalyticRealization line 1).2.regularMap_eval]
  have ht : p.1.hom.appLE ⊤ ⊤ (by simp) = p.1.hom.appTop := Scheme.Hom.appLE_eq_app _
  exact congr((Scheme.ΓSpecIso (.of ℂ)).hom ($ht coordSection))

private def pointOnLine (z : ℂ) : LinePoints :=
  ⟨linePoint z, mem_analyticOpen.mpr (ComplexPoints.mem_top _)⟩

/-- The holomorphic coordinate takes the given value at every point of the affine line. -/
private theorem coord_point (z : ℂ) : coord (pointOnLine z) = z := by
  rw [coord_eq]
  change (Scheme.ΓSpecIso (.of ℂ)).hom
    ((AffineSpace.homOfVector (𝟙 _) (fun _ : Fin 1 => (Scheme.ΓSpecIso (.of ℂ)).inv z)).appTop
      (AffineSpace.coord _ (0 : Fin 1))) = z
  rw [AffineSpace.homOfVector_appTop_coord]
  simp

private theorem coord_bijective : Function.Bijective coord := by
  refine ⟨?_, fun z => ⟨pointOnLine z, coord_point z⟩⟩
  intro a b hab
  apply Subtype.ext
  apply ComplexPoints.ext
  apply AffineSpace.hom_ext
  · exact a.1.hom_comp.trans b.1.hom_comp.symm
  · intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).hom).1
    simpa only [coord_eq] using hab

private theorem coordinateChart : ∃ e : LinePoints ≃ₜ ℂ, ⇑e = coord ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace 1) e.symm := by
  have hdim : Module.finrank ℂ (CoordinateSpace 1) = 1 := finrank_euclideanSpace_fin
  let u : ℂ ≃L[ℂ] CoordinateSpace 1 := ContinuousLinearEquiv.ofFinrankEq
    ((Module.finrank_self ℂ).trans hdim.symm)
  have hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace 1) u := u.differentiable.mdifferentiable
  obtain ⟨e, he, hi⟩ := MDifferentiable.exists_homeomorph_of_bijective hdim
    (hu.comp (coord.contMDiff.mdifferentiable (by simp))) (u.bijective.comp coord_bijective)
  refine ⟨e.trans u.symm.toHomeomorph, ?_, hi.comp hu⟩
  funext p
  change u.symm (e p) = coord p
  rw [show e p = u (coord p) from congrFun he p, u.symm_apply_apply]

private abbrev reciprocal := RiemannSphere.chartCoe.symm.trans RiemannSphere.chartInfty

private def xChart : LinePoints ≃ₜ ℂ := coordinateChart.choose
private def yChart := xChart.toOpenPartialHomeomorph.trans reciprocal

/-- The reciprocal coordinate is biholomorphic on the punctured affine line. In the algebraic
coordinate its transition is `z ↦ z⁻¹`, with domain exactly the nonzero complex numbers. -/
example : yChart.source = {p | coord p ≠ 0} ∧
    MDifferentiableOn 𝓘(ℂ, CoordinateSpace 1) 𝓘(ℂ) yChart yChart.source ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace 1) yChart.symm yChart.target ∧
    (xChart.toOpenPartialHomeomorph.symm.trans yChart).source = {z | z ≠ 0} ∧
    ∀ z : ℂ, z ≠ 0 → xChart.toOpenPartialHomeomorph.symm.trans yChart z = z⁻¹ := by
  have hx : ⇑xChart = coord := coordinateChart.choose_spec.1
  have hd : MDifferentiable 𝓘(ℂ, CoordinateSpace 1) 𝓘(ℂ) xChart :=
    hx ▸ coord.contMDiff.mdifferentiable (by simp)
  have hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, CoordinateSpace 1) xChart.symm :=
    coordinateChart.choose_spec.2
  have hr : reciprocal ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).compatible (by simp [RiemannSphere.atlas_eq])
      (by simp [RiemannSphere.atlas_eq])
  have hf := (contMDiffOn_of_mem_contDiffGroupoid hr).mdifferentiableOn (by simp)
  have hb := (contMDiffOn_of_mem_contDiffGroupoid
    ((contDiffGroupoid ω 𝓘(ℂ)).symm hr)).mdifferentiableOn (by simp)
  refine ⟨?_, hf.comp hd.mdifferentiableOn (fun p hp => hp.2),
    hi.comp_mdifferentiableOn (hb.mono fun z hz => hz.1), ?_, ?_⟩
  · ext p
    simp [yChart, reciprocal, hx]
  · ext z
    simp [yChart, reciprocal]
  · intro z _
    change (xChart (xChart.symm z))⁻¹ = z⁻¹
    rw [xChart.apply_symm_apply]
