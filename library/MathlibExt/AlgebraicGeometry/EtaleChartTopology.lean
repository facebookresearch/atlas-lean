/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleChartPullbacks

/-!
# The topology on a scheme chart

The chart functor preserves pullbacks and covering families. Conversely, each
covering sieve of charts above an étale `U`-scheme lifts to a covering sieve
of étale `U`-schemes.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations

namespace MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X)

private abbrev schemeForget (S : Scheme.{u}) := Scheme.Etale.forget S ⋙ Over.forget S

/-- Composition with a chart preserves cartesian squares of étale schemes over it. -/
instance EtaleChart.reindex_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan U.reindex where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl
    let g := K.map WalkingCospan.Hom.inr
    have h := IsPullback.of_hasPullback f g
    have hs := h.map (schemeForget U.scheme)
    have hp : PreservesLimit (cospan f g) U.reindex :=
      h.preservesLimit_cospan_iff.mpr (ChartHom.isPullback hs)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

private abbrev etaleProperty : MorphismProperty Scheme.{u} := @Etale

private abbrev chartCovers (X : SourceSpace.{u}) :=
  (Scheme.precoverage etaleProperty).comap (chartForget X)

private theorem chartCovers_le (X : SourceSpace.{u}) :
    (chartCovers X).toGrothendieck ≤ smallEtaleTopology X := by
  apply Functor.le_inducedTopology_iff.mpr
  exact (chartForget X).isContinuous_toGrothendieck_of_pullbacksPreservedBy
    (chartCovers X) (Scheme.precoverage etaleProperty) le_rfl

private theorem smallTopology_comap (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P] (S : Scheme.{u}) :
    S.smallGrothendieckTopology (Q := P) P =
      ((Scheme.precoverage P).comap
        (MorphismProperty.Over.forget P ⊤ S ⋙ Over.forget S)).toGrothendieck := by
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology S le_rfl,
    Precoverage.comap_comp]
  exact Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck

/-- A sheaf on the space chart site restricts to a sheaf on the scheme's small étale site. -/
instance EtaleChart.reindex_continuous : U.reindex.IsContinuous U.scheme.smallEtaleTopology
    (smallEtaleTopology X) := by
  let J := (Scheme.precoverage etaleProperty).comap (schemeForget U.scheme)
  rw [show U.scheme.smallEtaleTopology = J.toGrothendieck from
    smallTopology_comap etaleProperty U.scheme]
  have h : J ≤ (chartCovers X).comap U.reindex := by
    rw [← Precoverage.comap_comp]
    exact le_rfl
  have hc := U.reindex.isContinuous_toGrothendieck_of_pullbacksPreservedBy J (chartCovers X) h
  constructor
  intro G
  apply U.reindex.op_comp_isSheaf_of_isSheaf_type J.toGrothendieck
    (K := (chartCovers X).toGrothendieck)
  exact Presieve.isSheaf_of_le _ (chartCovers_le X) ((isSheaf_iff_isSheaf_of_type ..).mp G.property)

/-- Every chart-site covering sieve of a test over `U` lifts to a small étale covering sieve. -/
instance EtaleChart.reindex_cocontinuous : U.reindex.IsCocontinuous U.scheme.smallEtaleTopology
    (smallEtaleTopology X) where
  cover_lift {Z S} hS := by
    have h := (CoverPreserving.of_isContinuous (chartForget X)
      ((chartForget X).inducedTopology Scheme.etaleTopology) Scheme.etaleTopology).cover_preserve hS
    obtain ⟨D, hD⟩ := Scheme.exists_cover_of_mem_grothendieckTopology h
    rw [show U.scheme.smallEtaleTopology = U.scheme.smallEtalePretopology.toGrothendieck from
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology _
        (P := etaleProperty) (Q := etaleProperty) le_rfl]
    apply (Scheme.mem_toGrothendieck_smallPretopology (P := etaleProperty)
      (Q := etaleProperty) _ _).mpr
    intro z
    obtain ⟨i, y, hy⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp D.mem₀).1 z
    obtain ⟨W, f, k, hf, he⟩ := hD _ _ ⟨i⟩
    let f₀ : W.scheme ⟶ Z.left := f.schemeMap
    have hf₀ : Etale f₀ := ChartHom.etale f
    let Y : U.scheme.Etale := Scheme.Etale.mk (f₀ ≫ Z.hom)
    let t : Y ⟶ Z := MorphismProperty.Over.homMk f₀ rfl
    let a : U.reindex.obj Y ⟶ W := ⟨𝟙 _, by
      change represented.map (𝟙 _) ≫ W.map = represented.map (f₀ ≫ Z.hom) ≫ U.map
      rw [represented.map_id, Category.id_comp, represented.map_comp, Category.assoc]
      exact f.commutes.symm⟩
    refine ⟨Y, t, k y, ?_, hf₀, ?_⟩
    · change S (U.reindex.map t)
      exact (show a ≫ f = U.reindex.map t from ChartHom.ext (Category.id_comp f₀)) ▸
        S.downward_closed hf a
    · change (k ≫ f₀) y = z
      exact (congrArg (fun p : D.X i ⟶ Z.left ↦ p y) he.symm).trans hy

end MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
