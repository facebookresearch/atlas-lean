/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ROCConvexHull
import Mathlib.Tactic

/-! # Tests for the ROC convex hull

* For the ROC points $(0, 0)$, $(0.2, 0.6)$, $(0.4, 0.7)$ and $(1, 1)$ and the weights $a = 1$,
  $b = 2$, every point of the convex hull costs at least $1$.
* A classifier at $(0.4, 0.65)$, with others at $(0.2, 0.6)$ and $(1, 1)$, is optimal for no
  positive weights: the mixture $(0.4, 0.7)$ dominates it.

The first example holds for every point of the hull; the second has no hypothesis. -/

namespace CSLibExtTest.MachineLearning.ROCConvexHull

open Cslib.MachineLearning.ROCConvexHull

-- the ROC points `(0, 0)`, `(0.2, 0.6)`, `(0.4, 0.7)` and `(1, 1)`
private noncomputable def p : Fin 4 → ℝ × ℝ := ![(0, 0), (1 / 5, 3 / 5), (2 / 5, 7 / 10), (1, 1)]

/-- Every point of the hull costs at least $1$ for the weights $a = 1$, $b = 2$. -/
example {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (Set.range p)) : 1 ≤ cost 1 2 q := by
  obtain ⟨i, hi⟩ := exists_isMinOn p 1 2
  have hi : cost 1 2 (p i) ≤ cost 1 2 q := hi hq
  have : 1 ≤ cost 1 2 (p i) := by
    fin_cases i <;> norm_num [cost, p]
  linarith

-- a classifier below the segment from `(0.2, 0.6)` to `(1, 1)`
private noncomputable def p' : Fin 3 → ℝ × ℝ := ![(1 / 5, 3 / 5), (2 / 5, 13 / 20), (1, 1)]

/-- The classifier at $(0.4, 0.65)$ is optimal for no positive weights. -/
example : ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    IsMinOn (cost a b) (convexHull ℝ (Set.range p')) (p' 1) := by
  rw [exists_isMinOn_iff p' 1]
  intro h
  have hmem : (3 / 4 : ℝ) • p' 0 + (1 / 4 : ℝ) • p' 2 ∈ convexHull ℝ (Set.range p') :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self 0))
      (subset_convexHull ℝ _ (Set.mem_range_self 2)) (by norm_num) (by norm_num) (by norm_num)
  have := h _ hmem (by norm_num [p']) (by norm_num [p'])
  have h2 := congrArg Prod.snd this
  norm_num [p'] at h2

end CSLibExtTest.MachineLearning.ROCConvexHull
