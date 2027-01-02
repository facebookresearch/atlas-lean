/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A bound for the tangent

`|tan x| ≤ 1` for `|x| ≤ π/4`: the tangent increases on `(-π/2, π/2)` and `tan (π/4) = 1`. -/

namespace Real

/-- **The tangent is at most one in absolute value on $[-\pi/4, \pi/4]$.** For every real
number $x$ with $|x| \le \pi/4$, we have $|\tan x| \le 1$. -/
public theorem abs_tan_le_one_of_abs_le_pi_div_four {x : ℝ} (hx : |x| ≤ π / 4) : |tan x| ≤ 1 := by
  have hpi := pi_pos
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have mem (y : ℝ) (h : -(π / 4) ≤ y) (h' : y ≤ π / 4) : y ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith, by linarith⟩
  have lo := strictMonoOn_tan.monotoneOn (mem _ le_rfl (by linarith)) (mem x h₁ h₂) h₁
  have hi := strictMonoOn_tan.monotoneOn (mem x h₁ h₂) (mem _ (by linarith) le_rfl) h₂
  simp only [tan_neg, tan_pi_div_four] at lo hi
  exact abs_le.mpr ⟨lo, hi⟩

end Real
