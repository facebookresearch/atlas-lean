/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.WeightedSeries

open MathlibExt.OrbitPotential Set

example (w : ℕ → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : Summable w) :
    ContDiff ℝ 2 (fun y : ℝ => ∑' i, w i * (0 + y)) := by
  exact (weighted_series (f := fun z : ℝ × ℝ => z.1 + z.2) (p := fun _ => 0)
    isOpen_univ (contDiff_fst.add contDiff_snd).contDiffOn (isCompact_singleton (x := 0))
    (by simp) (fun _ => rfl) hn hw).1
