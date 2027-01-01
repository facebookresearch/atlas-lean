/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.MinorFrequencies

open Filter MathlibExt.NumberTheory.PrimeClosure
open scoped Topology

example {N : ℕ → ℕ} {θ : ℕ → ℝ} (h : Minor atTop N θ) (r : ℕ → ℚ) :
    Tendsto (fun i => loss (N i) (θ i) (r i)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _),
    fun ε he => ?_⟩
  filter_upwards [h.eventually_loss (half_pos he)] with i hi
  exact (hi (r i)).trans_lt (half_lt_self he)
