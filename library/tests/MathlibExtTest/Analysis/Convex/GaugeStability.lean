/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.GaugeStability
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Set Metric ConvexGaugeStability

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.19(a,b), p. 34, https://www.jirka.org/ra/.
-- Part (a) uses the metric of the supplied norm, not a fixed coordinate norm.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCompact (closedBall (0 : E) 1) ∧ Convex ℝ (closedBall (0 : E) 1) ∧
      ∀ x ∈ closedBall (0 : E) 1, -x ∈ closedBall (0 : E) 1 := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, fun x hx => ?_⟩
  simpa only [mem_closedBall_zero_iff, norm_neg] using hx

-- For part (b), the gauge is a norm (a definite seminorm) and recovers the given ball.
example (n : ℕ) {S : Set (Fin n → ℝ)} (hS : IsCompact S) (hc : Convex ℝ S) (h0 : 0 ∈ S)
    (hn : ∀ x ∈ S, -x ∈ S) (hspan : Submodule.span ℝ S = ⊤) :
    ∃ p : Seminorm ℝ (Fin n → ℝ), (p : (Fin n → ℝ) → ℝ) = gauge S ∧
      (∀ x, 0 < p x ↔ x ≠ 0) ∧ p.closedBall 0 1 = S := gauge_norm hS hc h0 hn hspan

-- An open half-line and its closure need not be compact or symmetric. They do have
-- finite Hausdorff distance (zero), so the quantitative theorem identifies their gauges.
example (x : ℝ) : gauge (Ioi (-1 : ℝ)) x = gauge (Ici (-1 : ℝ)) x := by
  have h₀ : hausdorffEDist (Ioi (-1 : ℝ)) (Ici (-1)) = 0 := by
    rw [← hausdorffEDist_closure_left, closure_Ioi, hausdorffEDist_self]
  have hb : ball (0 : ℝ) 1 ⊆ Ioi (-1) := by rw [Real.ball_eq_Ioo]; simpa using
    (show Ioo (-1 : ℝ) 1 ⊆ Ioi (-1) from fun _ h => h.1)
  have h := hausdorff_bound zero_lt_one (h₀.trans_ne ENNReal.zero_ne_top)
    (convex_Ioi _) (convex_Ici _) hb (hb.trans Ioi_subset_Ici_self) x
  exact sub_eq_zero.mp (by simpa [hausdorffDist, h₀] using h)

-- Without a fixed positive inradius, nested intervals can get arbitrarily close while
-- their gauges at 1 diverge from each other. The exact distance is 1/(n+1).
example (n : ℕ) : let r := 1 / ((n : ℝ) + 1)
    let S := closedBall (0 : ℝ) r
    let T := closedBall (0 : ℝ) (r + r)
    hausdorffDist S T = r ∧ |gauge S 1 - gauge T 1| = ((n : ℝ) + 1) / 2 := by
  intro r S T
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hd, he⟩ := sharp_intervals hr hr.le
  refine ⟨hd, he.trans ?_⟩
  dsimp [r]; field_simp; ring
