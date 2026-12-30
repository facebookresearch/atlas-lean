/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Wreath

/-! A commutator of two distinct generators can be separated. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] (h : Separates G 4) :
    ∃ f : Bool → G, f false * f true * (f false)⁻¹ * (f true)⁻¹ ≠ 1 := by
  obtain ⟨f, hf⟩ := h Bool [(false, true), (true, true), (false, false), (true, false)]
    (by simp) (by decide) (by simp)
  exact ⟨f, by simpa [FreeGroup.Lift.aux, mul_assoc] using hf⟩
