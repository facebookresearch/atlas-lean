/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.ReturnFlag

/-! # A late return near a nonisolated form -/

open MathlibExt.NumberTheory.TernaryShear Set Filter Topology

example {Z : Set Mat} {Δ ε : ℝ} {y : Mat} (hm : MinimalSet Z) (hy : y ∈ Z)
    (hz : Z ⊆ frames Δ ε) (hd : 0 < Δ) (he : 0 < ε)
    (hf : ∃ᶠ x in 𝓝 y, x ∈ frames Δ ε ∧ form x ≠ form y) :
    ∃ A, Upper A ∧ Preserves y A ∧ A 0 1 < 0 := by
  obtain ⟨K, hk, hr⟩ := compact_frames hd he
  obtain ⟨N, ho, hn, h⟩ := return_flag (frames_stable Δ ε) (hz hy)
    (unit_of_det hd (hz hy).1) (hm.near_line hy hz hd he) hf
  obtain ⟨t, ht, γ, hγ⟩ := hm.late hy hk (fun _ hx => hr (hz hx)) ho hn 1
  obtain ⟨A, ha, hp, _, hb⟩ := h t γ hγ
  exact ⟨A, ha, hp, neg_of_add_lt_left ((abs_lt.mp hb).2.trans ht)⟩
