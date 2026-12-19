/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RegularValueThreeAtCubicTwoTorsion
import Mathlib.Algebra.Field.ZMod

#print axioms MathlibExt.NumberTheory.regular_value_three_at_cubic_two_torsion

open MathlibExt.NumberTheory WeierstrassCurve.Affine Polynomial in
/-- The result holds in characteristic two: over `ZMod 2` it still gives the local witness. -/
example :
    let W : WeierstrassCurve.Affine (ZMod 2) := ⟨0,0,0,1,0⟩
    ∃ ev : W.CoordinateRing →+* ZMod 2, ∃ h : (RingHom.ker ev).IsPrime,
      @CubicFractionValueThree W.CoordinateRing _ (RingHom.ker ev) h
        (CoordinateRing.XClass W 0) (CoordinateRing.YClass W (C 0)) := by
  obtain ⟨ev,-,-,-,-,h,w⟩ := regular_value_three_at_cubic_two_torsion (ZMod 2)
  exact ⟨ev,h,w⟩
