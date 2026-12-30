/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.ComparisonCoordinates
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootChartUnion

/-!
# Coordinates of the universal framed root

The fibre equivalence transports the universal root to an actual stack point. In its induced
frame the section coordinate is the chart coordinate and the power identification has
coefficient the inverse of the frame parameter.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootChartCoordinates
open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks RootScalars FramedCoordinates BaseFrames
open FrameEquations RootChartUnion
universe u
variable {X : Scheme.{u}} {L : X.Modules} (s : Section L) (n : ℕ) (B : Over X)
variable (b : structureModule B.left ≅ (pb B.hom).obj L) (R : RootStack L s n)

/-- The coordinates of the identity point of the framed chart. -/
abbrev universal := FramedChart.chartPoints (pullbackSection B.hom s) n b (chartB s n B b) (𝟙 _)
/-- The counit identifies the chosen fibre object with the constructed universal root. -/
abbrev chi := ((R.fibre (chartX s n B b)).counitIso.app (root s n B b)).hom

/-- The unit frame transported to the universal object of the given pseudofunctor. -/
def frame : structureModule (chartX s n B b).left ≅ (ComparisonCoordinates.rootObj R
    (point s n B b R)).module :=
  (chi s n B b R).iso.symm

/-- The universal section is the chart root coordinate in its frame. -/
lemma section_frame : sectionCoord (ComparisonCoordinates.rootObj R (point s n B b R))
    (frame s n B b R) = (universal s n B b).val.2 := by
  let U := chartX s n B b
  let t := (universal s n B b).val.2
  have h := (chi s n B b R).section_compat
  exact (congrArg (fun k ↦ scalar U.left (End.of k)) h).trans ((scalar U.left).apply_symm_apply t)

private lemma power_frame : powerBasis (ComparisonCoordinates.rootObj R (point s n B b R))
    (frame s n B b R) =
    (unitEquiv (chartX s n B b).left).symm (universal s n B b).val.1⁻¹ ≪≫ over (toBase s n B b)
      b := by
  let U := chartX s n B b
  let q := sectionPower (𝟙 (structureModule U.left)) n
  have hq : IsIso q := FramedObjects.isIso_powerId U.left n
  let j := asIso q
  let i := (unitEquiv U.left).symm (universal s n B b).val.1⁻¹
  let l := pull (chartB s n B b).hom b
  let c := pbOver (toBase s n B b) L
  let k := (chi s n B b R).inv
  have h := k.power
  apply Iso.ext
  change j.hom ≫ powerMap k.iso.hom n ≫ _ = i.hom ≫ l.hom ≫ c.hom
  erw [h]
  change j.hom ≫ (j.inv ≫ i.hom ≫ l.hom) ≫ c.hom = _
  erw [Category.assoc j.inv, Category.assoc i.hom, j.hom_inv_id_assoc]

/-- The universal power identification has the inverse frame coordinate as coefficient. -/
lemma coeff_frame : coeff (toBase s n B b) b (ComparisonCoordinates.rootObj R (point s n B b R))
    (frame s n B b R) =
    (universal s n B b).val.1⁻¹ := by
  unfold coeff
  rw [power_frame]
  let v := (universal s n B b).val.1⁻¹
  let i := (unitEquiv (chartX s n B b).left).symm v
  let j := over (toBase s n B b) b
  apply Units.ext
  rw [ratio_val]
  change scalar _ (End.of ((i.hom ≫ j.hom) ≫ j.inv)) = _
  rw [Category.assoc, j.hom_inv_id, Category.comp_id]
  exact congrArg Units.val ((unitEquiv _).apply_symm_apply v)

end RootChartCoordinates
end AlgebraicGeometry.RootStackArtin
