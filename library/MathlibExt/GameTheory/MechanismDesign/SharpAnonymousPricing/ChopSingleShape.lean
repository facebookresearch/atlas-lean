/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.FamilyStep
public import MathlibExt.GameTheory.MechanismDesign.HullChop
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The shape of a single raised and chopped curve

A wrapper of the public `RevenueCurveLaw.hullChop_shape`; directly on `hullChop`. -/

open Set
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- **Raising and chopping preserve Lemma 2 shape.** Given `Lemma2Shape r a`, `r 0 ≤ c ≤ r a`,
and `d ≤ c` (dropping `0 ≤ d` is derived here), we have `Lemma2Shape (hullChop r a c d) a`. -/
theorem lemma2Shape_raiseChop {r : ℝ → ℝ} {a c d : ℝ} (h : Lemma2Shape r a)
    (hc0 : r 0 ≤ c) (hca : c ≤ r a) (hdc : d ≤ c) :
    Lemma2Shape (hullChop r a c d) a := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hullChop_shape h.concave h.cont h.zero_nonneg h.pos h.lt_one
    h.mono h.lin hc0 hca hdc
  exact ⟨h1, h2, h4, h.pos, h.lt_one, h5, h6⟩

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
