/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.RelativeUnits
public import Mathlib.Analysis.Complex.Basic

/-!
# The relative multiplicative group of the complex numbers over the reals

Even for a quadratic extension, the relative multiplicative group is not finitely generated.
-/

@[expose] public section

namespace MathlibExt.FieldTheory

example : ¬ Group.FG (ℂˣ ⧸ (Units.map (algebraMap ℝ ℂ).toMonoidHom).range) := by
  apply not_fg_units_quotient ℝ ℂ
  intro h
  obtain ⟨r, hr⟩ := h Complex.I
  have hi : (r : ℂ).im = Complex.I.im := congrArg Complex.im hr
  simp at hi

end MathlibExt.FieldTheory
