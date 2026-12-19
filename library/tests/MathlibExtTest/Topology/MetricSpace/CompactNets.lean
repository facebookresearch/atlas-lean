/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.CompactNets

open Set Metric

-- Recover the pointwise net criterion, with strict distance at every radius.
example (X : Type*) [MetricSpace X] [CompleteSpace X] :
    CompactSpace X ↔ ∀ ε > (0 : ℝ), ∃ K : Set X, IsCompact K ∧
      ∀ x : X, ∃ y ∈ K, dist x y < ε := by
  simpa only [eq_univ_iff_forall, mem_thickening_iff] using
    compactSpace_iff_exists_isCompact_thickening_eq_univ X
