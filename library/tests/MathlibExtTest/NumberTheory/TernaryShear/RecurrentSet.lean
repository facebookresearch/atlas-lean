/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.RecurrentSet

/-! # Returns in a minimal subset of a frame orbit closure -/

open MathlibExt.NumberTheory.TernaryShear Set

example {x : Mat} {Δ ε : ℝ} (hd : 0 < Δ) (he : 0 < ε) (hx : x ∈ frames Δ ε) :
    ∃ y ∈ closure (orbit x), ∀ N : Set Mat, IsOpen N → y ∈ N →
      ∀ R : ℝ, ∃ t > R, ∃ γ, move t γ y ∈ N := by
  obtain ⟨K, hk, hr⟩ := compact_frames hd he
  have hc := frames_closed Δ ε
  have hs := frames_stable Δ ε
  obtain ⟨Z, hz, hm⟩ := minimal_exists hk hr hc hs hx
  obtain ⟨y, hy⟩ := hm.nonempty
  exact ⟨y, hz hy, fun _ ho hn => hm.late hy hk
    (fun _ h => hr (hs.orbit_closure hc hx (hz h))) ho hn⟩
