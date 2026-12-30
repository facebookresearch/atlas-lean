/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LaplaceTransform.ExponentialOrder
import MathlibExt.Analysis.SpecialFunctions.GaussianGrowth

/-! # Tests for `MathlibExt.Analysis.LaplaceTransform.ExponentialOrder`

Constants and exponentials are of exponential order, a global exponential bound
(`MathlibExt.Analysis.HasExpGrowth`) gives exponential order, and the definition ignores `f` on
an initial interval.
-/

open Real

namespace MathlibExt.Analysis.LaplaceTransform

/-- A constant function is of exponential order, with rate `0`. -/
example (a : ℝ) : HasExponentialOrder fun _ => a :=
  ⟨0, |a| + 1, 0, by positivity, le_rfl, fun t _ => by simp⟩

/-- `exp (2 t)` is of exponential order, with rate `2`. -/
example : HasExponentialOrder fun t => exp (2 * t) :=
  ⟨2, 1, 0, one_pos, le_rfl, fun t _ => by simp [abs_of_pos (exp_pos _)]⟩

/-- A global bound `|f x| ≤ M exp (c |x|)` gives exponential order. -/
example {f : ℝ → ℝ} (hf : MathlibExt.Analysis.HasExpGrowth f) : HasExponentialOrder f := by
  obtain ⟨A, c, hA, -, hb⟩ := hf.affine_bound 0 1
  refine ⟨c, A + 1, 0, by linarith, le_rfl, fun t ht => ?_⟩
  have h := hb 0 (-1) t (by simp) (by simp)
  rw [show (0 : ℝ) - -1 * t = t by ring, abs_of_pos ht] at h
  nlinarith [exp_pos (c * t)]

/-- Values on an initial interval do not matter: a function that agrees with a function of
exponential order beyond some point is of exponential order. -/
example {f g : ℝ → ℝ} (hf : HasExponentialOrder f) (S : ℝ) (hfg : ∀ t > S, g t = f t) :
    HasExponentialOrder g := by
  obtain ⟨c, M, T, hM, hT, hb⟩ := hf
  refine ⟨c, M, max T (max S 0), hM, le_max_of_le_right (le_max_right _ _), fun t ht => ?_⟩
  rw [hfg t (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht)]
  exact hb t (lt_of_le_of_lt (le_max_left _ _) ht)

end MathlibExt.Analysis.LaplaceTransform
