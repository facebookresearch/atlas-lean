/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RootStackArtin
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FrameFibre
public import Mathlib.Data.ZMod.Basic

/-!
# Testing the Artin root-stack atlas

The atlas does not require an invertible exponent. Over the nonreduced ring `ℤ/4`, a square
root of zero can be nonzero. Changing its frame by `-1` fixes its section coordinate but must
not identify its comparison arrow with the identity.
-/

public noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.RootStackArtin

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks
open _root_.AlgebraicGeometry.RootStackArtin
open WantedExt.AlgebraicGeometry.RootStacksWanted

example (X : Scheme) (L : X.Modules) (hL : IsLineBundle L) (s : Section L)
    (R : RootStack L s 2) : Nonempty R.toRelativeStack.SmoothAtlas :=
  (root_stack_artin X L hL s 2 (by decide) R).2

/-- The frame fibre over `ℤ/4` of the zero section with root section `2`. -/
@[expose] def squareZeroFibre := FrameFibre.equiv (0 : ZMod 4) 2 2 1 (by decide)

example : (squareZeroFibre.symm (-1)).1.val.2 = 2 := by decide

example : (squareZeroFibre.symm (-1)).2.val ≠ (squareZeroFibre.symm 1).2.val := by decide

end MathlibExtTest.AlgebraicGeometry.RootStackArtin
