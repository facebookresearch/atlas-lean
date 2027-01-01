/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Sites.PreservesLimits
public import MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

/-!
# Composition of étale scheme charts

A `SchemeFibreSquare` gives commuting projections. In a `SchemeFibreModel` the comparison
with the fppf sheaf pullback is an isomorphism, so these projections form a pullback square.
Composing an étale scheme map with a chart gives another chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations

namespace MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

/-- The projections of a represented fibre model form a pullback of sheaves. -/
theorem SchemeFibreModel.isPullback {F : FppfSheaf.{u}} {U V : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b) :
    IsPullback (represented.map P.fst) (represented.map P.snd) a b := by
  let comparisonIso := P.comparison_iso
  exact IsPullback.of_iso_pullback ⟨P.commutes⟩ (asIso P.comparison)
    (pullback.lift_fst ..) (pullback.lift_snd ..)

/-- Precomposing a representably étale chart with an étale scheme map preserves the
representable étale base-change condition. -/
theorem EtaleChart.etale_precomp {X : SourceSpace.{u}} (U : EtaleChart X)
    {Z : Scheme.{u}} (f : Z ⟶ U.scheme) [Etale f] :
    IsRepresentablyEtale (represented.map f ≫ U.map) := by
  intro V b
  obtain ⟨P, hP⟩ := U.etale V b
  have hpb : PreservesLimitsOfShape WalkingCospan represented.{u} := inferInstanceAs
    (PreservesLimitsOfShape WalkingCospan
      (GrothendieckTopology.uliftYoneda.{u + 1} Scheme.fppfTopology.{u}))
  have h := ((IsPullback.of_hasPullback f P.fst).map represented).paste_vert P.isPullback
  rw [← represented.map_comp] at h
  let Q : SchemeFibreSquare (represented.map f ≫ U.map) b :=
    ⟨pullback f P.fst, pullback.fst _ _, pullback.snd _ _ ≫ P.snd, h.w⟩
  have e : Q.comparison = h.isoPullback.hom := by
    apply pullback.hom_ext <;> simp [Q, SchemeFibreSquare.comparison]
  exact ⟨⟨Q, e ▸ inferInstance⟩, Etale.etale_comp _ _⟩

/-- A compatible pair of ordinary scheme maps lifts to the represented fibre product. -/
def SchemeFibreModel.lift {F : FppfSheaf.{u}} {U V T : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    (f : T ⟶ U) (g : T ⟶ V) (h : represented.map f ≫ a = represented.map g ≫ b) :
    T ⟶ P.scheme := represented.preimage (P.isPullback.lift _ _ h)

/-- The lift recovers its first component under the first projection. -/
@[simp] theorem SchemeFibreModel.lift_fst {F : FppfSheaf.{u}} {U V T : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    (f : T ⟶ U) (g : T ⟶ V) (h) : P.lift f g h ≫ P.fst = f := by
  apply represented.map_injective
  simp only [Functor.map_comp, SchemeFibreModel.lift, Functor.map_preimage,
    IsPullback.lift_fst]

/-- The lift recovers its second component under the second projection. -/
@[simp] theorem SchemeFibreModel.lift_snd {F : FppfSheaf.{u}} {U V T : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    (f : T ⟶ U) (g : T ⟶ V) (h) : P.lift f g h ≫ P.snd = g := by
  apply represented.map_injective
  simp only [Functor.map_comp, SchemeFibreModel.lift, Functor.map_preimage,
    IsPullback.lift_snd]

/-- The two projections jointly distinguish maps of schemes into a fibre model. -/
theorem SchemeFibreModel.hom_ext {F : FppfSheaf.{u}} {U V T : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (P : SchemeFibreModel a b)
    {f g : T ⟶ P.scheme} (h₁ : f ≫ P.fst = g ≫ P.fst) (h₂ : f ≫ P.snd = g ≫ P.snd) : f = g :=
  represented.map_injective (P.isPullback.hom_ext
    (by simpa only [← Functor.map_comp] using congrArg represented.map h₁)
    (by simpa only [← Functor.map_comp] using congrArg represented.map h₂))

/-- Chart arrows are determined by their underlying scheme maps. -/
@[ext (iff := false)] theorem ChartHom.ext {X : SourceSpace.{u}} {A B : EtaleChart X} {f g : A ⟶ B}
    (h : f.schemeMap = g.schemeMap) : f = g := by
  cases f
  cases g
  congr

/-- The functor from the small étale site of one chart to charts of the space. -/
def EtaleChart.reindex {X : SourceSpace.{u}} (U : EtaleChart X) :
    U.scheme.Etale ⥤ EtaleChart X where
  obj Z := ⟨Z.left, represented.map Z.hom ≫ U.map, U.etale_precomp Z.hom⟩
  map {Z W} h := ⟨h.left, by
    rw [← Category.assoc, ← Functor.map_comp, show h.left ≫ W.hom = Z.hom from h.w]⟩

end MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
