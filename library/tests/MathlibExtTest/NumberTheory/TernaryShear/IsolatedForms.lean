/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.IsolatedForms

/-! # Stabilization along convergent sequences of frames -/

open MathlibExt.NumberTheory.TernaryShear Filter Topology

example {g : ℕ → Mat} {x : Mat} {Δ ε : ℝ} (hd : 0 < Δ) (he : 0 < ε)
    (hg : ∀ n, g n ∈ frames Δ ε) (h : Tendsto g atTop (𝓝 x)) :
    ∀ᶠ n in atTop, form (g n) = form x := by
  have hx := (frames_closed Δ ε).mem_of_tendsto h (.of_forall hg)
  exact (h.eventually (isolated hd he hx)).mono fun n hn => hn (hg n)
