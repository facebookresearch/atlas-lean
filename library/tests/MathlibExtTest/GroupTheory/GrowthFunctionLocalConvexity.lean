/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GrowthFunctionLocalConvexity
import Mathlib.Tactic.Push

/-!
# Strict midpoint violations

Extract a single infinite group and finite generating family witnessing a strict violation
above every prescribed threshold, rather than changing the group with the threshold.
-/

open MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Infinite G) (ι : Type) (_ : Finite ι)
    (P : Group.Generators G ι), ∀ N : ℕ, ∃ n ≥ N,
      P.growth (n - 1) + P.growth (n + 1) < 2 * P.growth n := by
  classical
  have h := growthFunctionLocallyConvex_refuted
  unfold growthFunctionLocallyConvex at h
  push Not at h
  obtain ⟨G, gG, hG, ι, hι, P, hP⟩ := h
  exact ⟨G, gG, hG, ι, hι, P, hP⟩
