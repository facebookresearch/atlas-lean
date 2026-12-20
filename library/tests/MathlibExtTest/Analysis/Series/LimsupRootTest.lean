/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.LimsupRootTest

open Filter Topology RealSeries
open scoped ENNReal
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

-- Includes both boundary cases r = 0 and r = 1.
example (r : ℝ) (hr : 0 ≤ r) : rootLimsup (fun n => r ^ (n + 1)) = ENNReal.ofReal r := by
  unfold rootLimsup
  simp only [abs_of_nonneg (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr (Nat.succ_ne_zero _),
    limsup_const]

-- A limsup of infinity is covered; the conclusion excludes even conditional convergence.
example {a : ℕ → ℝ} (h : rootLimsup a = ⊤) : ¬ ∃ s, OrderedHasSum a s := by
  rintro ⟨s, hs⟩
  exact not_orderedHasSum_of_one_lt_rootLimsup (by simp [h]) s hs
