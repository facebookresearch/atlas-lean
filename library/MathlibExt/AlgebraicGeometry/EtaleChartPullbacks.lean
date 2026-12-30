/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleChartComposition

/-!
# Pullbacks of étale charts

Chart arrows are étale on the underlying schemes. Pullbacks exist in the category of charts,
and the forgetful functor to schemes preserves them.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations

namespace MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

variable {X : SourceSpace.{u}} {A B C : EtaleChart X}

private def swapModel {F : FppfSheaf.{u}} {S T : Scheme.{u}}
    {a : represented.obj S ⟶ F} {b : represented.obj T ⟶ F}
    (P : SchemeFibreModel a b) (Q : SchemeFibreModel b a) : P.scheme ≅ Q.scheme where
  hom := Q.lift P.snd P.fst P.commutes.symm
  inv := P.lift Q.snd Q.fst Q.commutes.symm
  hom_inv_id := P.hom_ext (by simp) (by simp)
  inv_hom_id := Q.hom_ext (by simp) (by simp)

/-- A morphism of étale charts is étale on the underlying schemes. -/
instance ChartHom.etale (f : A ⟶ B) : Etale f.schemeMap := by
  obtain ⟨P, hP⟩ := B.etale A.scheme A.map
  obtain ⟨Q, hQ⟩ := A.etale B.scheme B.map
  let e := swapModel P Q
  have hfst : Etale P.fst := by
    rw [← (show e.hom ≫ Q.snd = P.fst from Q.lift_snd ..)]
    infer_instance
  let s := P.lift f.schemeMap (𝟙 _)
    (f.commutes.trans (by rw [represented.map_id, Category.id_comp]))
  have hs : Etale (s ≫ P.snd) := by rw [show s ≫ P.snd = 𝟙 _ from P.lift_snd ..]; infer_instance
  have hs' := Etale.of_comp s P.snd
  rw [← (show s ≫ P.fst = f.schemeMap from P.lift_fst ..)]
  infer_instance

/-- A square of charts is cartesian if the underlying square of schemes is cartesian. -/
theorem ChartHom.isPullback {P : EtaleChart X} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C}
    (h : IsPullback a.schemeMap b.schemeMap f.schemeMap g.schemeMap) : IsPullback a b f g := by
  let w : a ≫ f = b ≫ g := ChartHom.ext h.w
  let l (s : PullbackCone f g) := h.lift s.fst.schemeMap s.snd.schemeMap
    ((chartForget X).congr_map s.condition)
  have hl (s : PullbackCone f g) : l s ≫ a.schemeMap = s.fst.schemeMap := h.lift_fst ..
  have hr (s : PullbackCone f g) : l s ≫ b.schemeMap = s.snd.schemeMap := h.lift_snd ..
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun s ↦ ⟨l s, ?_⟩)
    (fun s ↦ ChartHom.ext (hl s)) (fun s ↦ ChartHom.ext (hr s)) ?_)
  · rw [← a.commutes, ← Category.assoc, ← represented.map_comp, hl, s.fst.commutes]
  · intro s m hm₁ hm₂
    exact ChartHom.ext (h.hom_ext (((chartForget X).congr_map hm₁).trans (hl s).symm)
      (((chartForget X).congr_map hm₂).trans (hr s).symm))

private theorem chartPullback (f : A ⟶ C) (g : B ⟶ C) :
    ∃ (P : EtaleChart X) (a : P ⟶ A) (b : P ⟶ B),
      IsPullback a.schemeMap b.schemeMap f.schemeMap g.schemeMap := by
  let p := pullback.fst f.schemeMap g.schemeMap
  let q := pullback.snd f.schemeMap g.schemeMap
  let P : EtaleChart X := ⟨_, represented.map p ≫ A.map, A.etale_precomp p⟩
  refine ⟨P, ⟨p, rfl⟩, ⟨q, ?_⟩, IsPullback.of_hasPullback _ _⟩
  change represented.map q ≫ B.map = represented.map p ≫ A.map
  rw [← f.commutes, ← g.commutes, ← Category.assoc, ← Category.assoc, ← represented.map_comp,
    ← represented.map_comp, show q ≫ g.schemeMap = p ≫ f.schemeMap from pullback.condition.symm]

/-- Étale charts over a fixed space have pullbacks. -/
instance EtaleChart.hasPullbacks : HasPullbacks (EtaleChart X) := by
  let hp {A B C : EtaleChart X} (f : A ⟶ C) (g : B ⟶ C) : HasPullback f g := by
    obtain ⟨P, a, b, h⟩ := chartPullback f g
    exact (ChartHom.isPullback h).hasPullback
  exact hasPullbacks_of_hasLimit_cospan _

/-- Forgetting the chart structure sends chart pullbacks to scheme pullbacks. -/
instance chartForget_preservesPullbacks : PreservesLimitsOfShape WalkingCospan (chartForget X) where
  preservesLimit {K} := by
    let f := K.map WalkingCospan.Hom.inl
    let g := K.map WalkingCospan.Hom.inr
    obtain ⟨P, a, b, h⟩ := chartPullback f g
    have hp : PreservesLimit (cospan f g) (chartForget X) :=
      (ChartHom.isPullback h).preservesLimit_cospan_iff.mpr h
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

end MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
