/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Slopes after discarding a middle point

For successive horizontal displacements with positive widths, adjoining two displacements
averages their slopes with positive weights. If two successive slopes fail to rise, the
middle start cannot give a strictly better slope to a later target than both neighbors.
-/

public section

namespace SecantSlope
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Discarding a middle start with a non-increasing turn.** For three successive
positive widths `u,v,w` and signed rises `a,b,c`, if the first slope is at least the
second, the slope of the last two displacements together is no greater than the larger
of the slope of all three and the slope of the last one. Equality permits pruning a tie.

Source: derived from the adjacent-density comparisons in K.-M. Chung and H.-I. Lu, *An Optimal
Algorithm for the Maximum-Density Segment Problem*, arXiv:cs/0311020v1 (2003), [§1, equation
(1), p. 2](https://arxiv.org/pdf/cs/0311020v1#page=2). -/
theorem middle_le_max {u v w a b c : K} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (turn : b * u ≤ a * v) :
    (b+c)/(v+w) ≤ max ((a+b+c)/(u+v+w)) (c/w) := by
  let m := (b+c)/(v+w)
  have eq : m * (v+w) = b+c := div_mul_cancel₀ _ (ne_of_gt (add_pos hv hw))
  by_contra! better
  obtain ⟨all,last⟩ := max_lt_iff.mp better
  have h₁ : a+b+c < m*(u+v+w) := (div_lt_iff₀ (add_pos (add_pos hu hv) hw)).mp all
  have h₂ : c < m*w := (div_lt_iff₀ hw).mp last
  have l : a/u < m := (div_lt_iff₀ hu).mpr (by linarith only [h₁,eq])
  have r : m < b/v := (lt_div_iff₀ hv).mpr (by linarith only [h₂,eq])
  exact (not_lt_of_ge turn) ((div_lt_div_iff₀ hu hv).mp (l.trans r))

end SecantSlope
