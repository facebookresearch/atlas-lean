/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Analysis.Control.RecursiveLeastSquaresShared

open Filter MathlibExt.Analysis.Control.RecursiveLeastSquares.Internal
open scoped Topology

-- With zero increments the clock stays at one, so the estimate gives a constant bound.
example {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, x k) atTop (𝓝 L)) :
    ∃ K : ℝ, ∀ᶠ t in atTop, |∑ k ∈ Finset.range (t + 1), x k| ≤ K := by
  obtain ⟨K, hK⟩ := eventually_abs_sum_le_clock (a := fun _ => 0) (x := x)
    (fun _ => le_rfl) (L := L) (by simpa [clock] using h) zero_lt_one
  exact ⟨K + 1, by simpa using hK⟩
