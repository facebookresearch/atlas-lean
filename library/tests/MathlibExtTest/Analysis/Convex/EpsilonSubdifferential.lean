/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.EpsilonSubdifferential
import Mathlib.Tactic.Linarith

/-!
# Tests for the ε-subdifferential

The absolute value on `ℝ` at the point `1`: for `0 ≤ ε ≤ 2` the functional `z ↦ (1 - ε) z` is an
ε-subgradient, but for `ε > 0` it is not a subgradient, so the ε-subdifferential is strictly
larger than the subdifferential there. A function that is `+∞` at the base point has empty
ε-subdifferentials, and the monotonicity part of the main theorem moves an ε-subgradient to a
larger `ε`.
-/

namespace MathlibExtTest.Analysis.Convex.EpsilonSubdifferential

open _root_.MathlibExt.Analysis.Convex.EpsilonSubdifferential

/-- The absolute value on `ℝ`, with values in the extended reals. -/
noncomputable def absE (z : ℝ) : EReal := ((|z| : ℝ) : EReal)

/-- The functional `z ↦ (1 - ε) z` on `ℝ`. -/
noncomputable def slope (ε : ℝ) : ℝ →L[ℝ] ℝ := (1 - ε) • ContinuousLinearMap.id ℝ ℝ

-- `z ↦ (1 - ε) z` is an ε-subgradient of the absolute value at `1` for `0 ≤ ε ≤ 2`.
example (ε : ℝ) (h0 : 0 ≤ ε) (h2 : ε ≤ 2) : slope ε ∈ epsilonSubdifferential absE 1 ε := by
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => ?_⟩
  have hkey : (1 : ℝ) - ε + (1 - ε) * (y - 1) ≤ |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      nlinarith
    · rw [abs_of_nonpos hy]
      nlinarith
  have happ : slope ε (y - 1) = (1 - ε) * (y - 1) := by simp [slope]
  simp only [absE, abs_one, happ]
  exact_mod_cast hkey

-- For `ε > 0` it is not a subgradient of the absolute value at `1`.
example (ε : ℝ) (hε : 0 < ε) : slope ε ∉ MetaMathlibExt.convexSubdifferential absE 1 := by
  intro hmem
  obtain ⟨-, -, h⟩ := MetaMathlibExt.mem_convexSubdifferential_iff.mp hmem
  have h0 := h 0
  have happ : slope ε (0 - 1) = -(1 - ε) := by simp [slope]
  simp only [absE, abs_one, happ, abs_zero] at h0
  have : (1 : ℝ) + -(1 - ε) ≤ 0 := by exact_mod_cast h0
  linarith

-- A function that is `+∞` at the base point has an empty ε-subdifferential.
example (ε : ℝ) : epsilonSubdifferential (fun _ : ℝ => (⊤ : EReal)) 0 ε = ∅ := by
  ext g
  simp [epsilonSubdifferential]

-- The monotonicity part of the main theorem: an ε-subgradient is an ε'-subgradient for `ε ≤ ε'`.
example (f : ℝ → EReal) (hf : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)}) (x ε ε' : ℝ)
    (hεε' : ε ≤ ε') (g : ℝ →L[ℝ] ℝ) (hg : g ∈ epsilonSubdifferential f x ε) :
    g ∈ epsilonSubdifferential f x ε' :=
  (isClosed_convex_monotone_iInter_epsilonSubdifferential f x hf).2.1 hεε' hg

end MathlibExtTest.Analysis.Convex.EpsilonSubdifferential
