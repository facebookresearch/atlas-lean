/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStacks
import MathlibExt.AlgebraicGeometry.RootStackArtin.Assembly

/-!
# The root stack is an Artin stack

The root stack of a line bundle with section and positive exponent has representable diagonal
and admits a smooth surjective atlas. The atlas is the disjoint union of framed charts. Over a
test scheme mapping to one chart open, a frame of the test root identifies the comparison fibre
of that chart with `𝔾_m` over the test scheme. These local identifications give smoothness and
surjectivity for the disjoint-union atlas; the exponent need not be invertible.

## References

* [C. Cadman, *Using stacks to impose tangency conditions on curves*
  (Definition 2.2.1 and Remark 2.2.2)][cadman2007tangency] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RootStacksWanted

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks
open _root_.AlgebraicGeometry.RootStackArtin

universe u

/-- The normalized positive-exponent root stack has an actual smooth atlas
and representable diagonal, even when the exponent is not invertible. -/
theorem root_stack_artin (X : Scheme.{u}) (L : X.Modules)
    (_line : IsLineBundle L) (s : Section L) (n : ℕ) (_positive : 0 < n)
    (R : RootStack L s n) : R.toRelativeStack.IsArtinStack := by
  obtain ⟨U, hU, _, b, w, hw⟩ := RootChartUnion.exists_chart_point s n R
  apply SchemeSpaceComparison.artin_of_schemes R.toRelativeStack
    (DiagonalGeometry.isoRepresentable R) _ w
  exact fun _ y ↦ Assembly.fibres R U hU b w hw y

end WantedExt.AlgebraicGeometry.RootStacksWanted
