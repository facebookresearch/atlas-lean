/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Base

open MathlibExt.Combinatorics.ErdosLovaszCoverFamily

-- The vertical line includes its own direction but not a finite slope.
example (x y : ZMod 11) : Sum.inl (x, y) ∈ line (none, x) ∧
    Sum.inr none ∈ line (none, x) ∧ Sum.inr (some 0) ∉ line (none, x) := by
  simp [line, intercept]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

-- Only the marked affine point loses twelve labels.
example (k : Mark) (P Q : ℕ) : labels P Q k (.inl k.2) = P - 12 ∧
    labels P Q k (.inr k.1.1) = Q := by
  simp [labels, weight]
