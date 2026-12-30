/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartUnitLaws
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartTensorLaws

/-!
# The symmetric monoidal extension on a chart

For a Deligne–Faltings chart over a commutative monoid, the chosen fraction lines form a
symmetric monoidal extension to the Grothendieck group, identified with the original lines on
positive weights.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Algebra
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {P : CommMonCat.{u}} (D : DeligneFaltingsChart X P)

/-- The normalized symmetric line extension on a chart’s Grothendieck group. -/
abbrev chart : GroupifiedChart D where
  line := chosenLine D
  invertible := chosenLine_invertible D
  unit := chosenUnit D
  multiplication := chosenMul D
  positive := positiveIso D
  positive_unit := chosenPositive_unit D
  positive_multiplication := positiveMultiplicationLaw D
  left_unit := leftUnitLaw D
  right_unit := rightUnitLaw D
  associativity := associativityLaw D
  symmetry := symmetryLaw D

end FractionDescent
end
