/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleChartComposition

/-!
# The adjoint to chart composition

On a chart `V` the right adjoint is represented by the scheme `V ×[X] U`,
viewed as an étale scheme over `U` by its second projection.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations

namespace MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

variable {X : SourceSpace.{u}} (U V : EtaleChart X)

private def fibreHomEquiv (P : SchemeFibreModel V.map U.map) (hP : Etale P.snd)
    (Z : U.scheme.Etale) : (U.reindex.obj Z ⟶ V) ≃ (Z ⟶ Scheme.Etale.mk P.snd) where
  toFun h := MorphismProperty.Over.homMk (P.lift h.schemeMap Z.hom h.commutes)
    (P.lift_snd ..)
  invFun k := ⟨k.left ≫ P.fst, by
    erw [represented.map_comp k.left P.fst, Category.assoc, P.commutes, ← Category.assoc,
      ← represented.map_comp k.left P.snd,
      show k.left ≫ P.snd = Z.hom from k.w]
    rfl⟩
  left_inv h := ChartHom.ext (P.lift_fst ..)
  right_inv k := by
    apply (Scheme.Etale.forget U.scheme ⋙ Over.forget _).map_injective
    exact P.hom_ext (P.lift_fst ..) ((P.lift_snd ..).trans k.w.symm)

/-- Composition with a chart has a right adjoint given by its represented fibre products. -/
instance EtaleChart.reindex_isLeftAdjoint : U.reindex.IsLeftAdjoint := by
  choose P hP using fun (V : EtaleChart X) ↦ V.etale U.scheme U.map
  let e := fun Z V ↦ fibreHomEquiv U V (P V) (hP V) Z
  apply (Adjunction.adjunctionOfEquivRight e ?_).isLeftAdjoint
  intro Z' Z V f g
  apply (Scheme.Etale.forget U.scheme ⋙ Over.forget _).map_injective
  apply (P V).hom_ext
  · change (P V).lift _ _ _ ≫ _ = (f.left ≫ (P V).lift _ _ _) ≫ _
    erw [Category.assoc, (P V).lift_fst, (P V).lift_fst]
    rfl
  · change (P V).lift _ _ _ ≫ _ = (f.left ≫ (P V).lift _ _ _) ≫ _
    erw [Category.assoc, (P V).lift_snd, (P V).lift_snd]
    exact f.w.symm

end MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
