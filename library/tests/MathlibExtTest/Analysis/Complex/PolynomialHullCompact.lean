/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PolynomialHullCompact
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax

/-!
# Tests for compactness and inclusion of the planar polynomial hull

The compactness statement applies to the empty set. For the unit circle the inclusion is strict:
the maximum modulus principle puts the center in the hull, but not on the circle.
-/

open Metric WantedExt.Analysis.PolynomialHullWanted
open scoped ENNReal

public section

namespace PolynomialHullTest

/-- **The empty hull.** The hull of the empty planar set is compact and empty. -/
theorem empty_hull : IsCompact (polynomialHull ∅ isCompact_empty).val ∧
    (polynomialHull ∅ isCompact_empty).val = ∅ := by
  refine ⟨isCompact_empty.polynomialHull_and_subset.1, Set.eq_empty_of_forall_notMem ?_⟩
  intro z hz
  have hOne := ((polynomialHull ∅ isCompact_empty).property z).mp hz 1
  simp at hOne

/-- **The hull of the unit circle strictly contains the circle.** The hull is compact, and
$0$ witnesses strict inclusion by the maximum modulus principle.

Source: [Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*
(§9.3, Proposition 9.3.2 and Example 9.3.3, pp. 214–215)][lebl2026gcca]. -/
theorem unitCircle_hull :
    IsCompact (polynomialHull (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)).val ∧
    sphere 0 1 ⊂ (polynomialHull (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)).val := by
  obtain ⟨hCompact, hSub⟩ := (isCompact_sphere (0 : ℂ) 1).polynomialHull_and_subset
  refine ⟨hCompact, hSub, fun hBack => ?_⟩
  have hBall : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hCenter : (0 : ℂ) ∈ (polynomialHull (sphere 0 1) (isCompact_sphere 0 1)).val := by
    apply ((polynomialHull (sphere 0 1) (isCompact_sphere 0 1)).property 0).mpr
    intro p
    obtain ⟨w, hw, hMax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
      ⟨0, hBall⟩ p.differentiable.diffContOnCl
    have hLe : ‖p.eval 0‖₊ ≤ ‖p.eval w‖₊ := isMaxOn_iff.mp hMax 0 (subset_closure hBall)
    exact (ENNReal.coe_le_coe.mpr hLe).trans (le_iSup
      (fun v : sphere (0 : ℂ) 1 => (‖p.eval v.val‖₊ : ℝ≥0∞)) ⟨w, frontier_ball_subset_sphere hw⟩)
  simpa [mem_sphere] using hBack hCenter

end PolynomialHullTest
