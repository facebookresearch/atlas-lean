/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Topology.Compactification.OnePoint.Inversion

/-!
# Tests for the reciprocal map from `ℂ` to the Riemann sphere

These examples evaluate `OnePoint.invCoe` at `0`, which goes to `∞` (not to the finite point
`↑(0⁻¹) = ↑0`), and at a nonzero number.
-/

@[expose] public section

namespace MathlibExtTest.Topology.Compactification.OnePoint.Inversion

example : _root_.OnePoint.invCoe 0 = _root_.OnePoint.infty := by simp

example : _root_.OnePoint.invCoe 0 ≠ ((0 : ℂ) : _root_.OnePoint ℂ) := by
  simp [_root_.OnePoint.infty_ne_coe]

example : _root_.OnePoint.invCoe 2 = ((2⁻¹ : ℂ) : _root_.OnePoint ℂ) :=
  _root_.OnePoint.invCoe_of_ne_zero two_ne_zero

end MathlibExtTest.Topology.Compactification.OnePoint.Inversion
