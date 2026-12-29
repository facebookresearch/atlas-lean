/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.EscapingColumns

/-! # Divergence with a missing coordinate -/

open MathlibExt.NumberTheory.TernaryShear Filter Topology Matrix

example {A : Mat} (ha : Transverse A) {n : ℕ → IVec} (hn : ∀ i, n i ≠ 0)
    (hz : ∀ i, ∃ j, n i j = 0) (z : Vec) :
    ¬ Tendsto (fun i : ℕ => U i *ᵥ A *ᵥ embed (n i)) atTop (𝓝 z) := by
  intro h
  obtain ⟨i, hi⟩ := (ha.eventually_full tendsto_natCast_atTop_atTop hn h).exists
  obtain ⟨j, hj⟩ := hz i
  exact hi j hj
