/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.ReturnFlag
import Mathlib.Tactic.Linarith

/-!
# Local isolation of forms

Fix a positive absolute determinant and a positive gap. At a member of
a minimal set of such frames, the restriction on close returns in the
absence of isolation is incompatible with arbitrarily late returns.
A fixed orbit move transfers local constancy back to every frame with
the same determinant and gap constraints.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

variable {Δ ε : ℝ} {y x : Mat}

private theorem no_late_upper (he : 0 < ε) (hu : IsUnit y.det) (hg : Gap ε (form y))
    (hl : ∀ R : ℝ, ∃ A, Upper A ∧ Preserves y A ∧ |A 0 0 - 1| < 1 ∧ R < |A 0 1|) : False := by
  obtain ⟨A, ha, pa, _, h⟩ := hl 0
  have hn : A 0 0 - 1 ≠ 0 :=
    sub_ne_zero.mpr fun heq => (abs_pos.mp h) (ha.zero_of_one pa he hu hg heq)
  obtain ⟨B, hb, pb, h1, h2⟩ := hl (|A 0 1| / |A 0 0 - 1|)
  rw [div_lt_iff₀ (abs_pos.mpr hn), mul_comm, ← abs_mul, ha.cross hb pa pb he hu hg,
    abs_mul] at h2
  exact h2.not_ge (mul_le_of_le_one_left (abs_nonneg _) h1.le)

private theorem near_minimal {Z : Set Mat} (hm : MinimalSet Z) (hy : y ∈ Z)
    (hz : Z ⊆ frames Δ ε) (hd : 0 < Δ) (he : 0 < ε) :
    ∀ᶠ x in 𝓝 y, x ∈ frames Δ ε → form x = form y := by
  have hu := unit_of_det hd (hz hy).1
  by_contra hn
  rw [not_eventually] at hn
  simp only [not_imp] at hn
  obtain ⟨N, ho, hyN, hr⟩ := return_flag (frames_stable Δ ε) (hz hy) hu
    (hm.near_line hy hz hd he) hn
  obtain ⟨K, hk, hK⟩ := compact_frames hd he
  apply no_late_upper he hu (hz hy).2
  intro R
  obtain ⟨t, ht, γ, hγ⟩ := hm.late hy hk (fun _ h => hK (hz h)) ho hyN (R + 1)
  obtain ⟨A, ha, pa, h0, h1⟩ := hr t γ hγ
  exact ⟨A, ha, pa, h0, by linarith [(abs_lt.mp h1).2, neg_le_abs (A 0 1)]⟩

/-- The form is locally constant among frames with fixed positive absolute
determinant and a common positive gap on all nonzero integral columns. -/
theorem isolated (hd : 0 < Δ) (he : 0 < ε) (hx : x ∈ frames Δ ε) :
    ∀ᶠ z in 𝓝 x, z ∈ frames Δ ε → form z = form x := by
  obtain ⟨K, hk, hr⟩ := compact_frames hd he
  have hc := frames_closed Δ ε
  have hs := frames_stable Δ ε
  obtain ⟨Z, hz, hm⟩ := minimal_exists hk hr hc hs hx
  obtain ⟨y, hy⟩ := hm.nonempty
  have hnear := near_minimal hm hy (hz.trans (hs.orbit_closure hc hx)) hd he
  obtain ⟨N, hN, ho, hn⟩ := mem_nhds_iff.mp hnear
  obtain ⟨_, hm', t, γ, rfl⟩ := mem_closure_iff_nhds.mp (hz hy) N (ho.mem_nhds hn)
  filter_upwards [(continuous_move t γ).continuousAt (x := x) |>.eventually
    (ho.mem_nhds hm')] with z h hz'
  apply pull_injective (basis_unit γ)
  change pull (form z) (basis γ) = pull (form x) (basis γ)
  rw [← form_move t, ← form_move t]
  exact (hN h (hs hz' t γ)).trans (hN hm' (hs hx t γ)).symm

end MathlibExt.NumberTheory.TernaryShear
