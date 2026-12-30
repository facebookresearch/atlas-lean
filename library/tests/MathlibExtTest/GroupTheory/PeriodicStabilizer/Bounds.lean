/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Bounds

/-! A vertex distinct from two low-weight vertices must supply the full bound. -/

open Equiv Equiv.Perm MathlibExt.GroupTheory.PeriodicStabilizer

example {D G H C L : Type} [Finite D] [Group G] [Group H] [MulAction Gᵐᵒᵖ C]
    {j : Bool → H →* G} {S : Bool → G → G → G → G → Prop} {A : G → ℕ}
    {s : Finset D} {F J : Perm D} {t : D → Bool} {v : Bool → C → L} {p : D → C}
    {w r : D → G} {g : D → H} (h : Layout j S A v s F J t p w r g)
    {x y z : D} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (c : Circuit (F * J) x []) (d : Circuit (F * J) y []) (e : Circuit (F * J) z [])
    (n : x ≠ y) (m : y ≠ z) (l : z ≠ x)
    (a : angle A (t x) (r x) < 78) (b : angle A (t y) (r y) < 78) :
    78 ≤ angle A (t z) (r z) := by
  by_contra! low
  obtain ⟨u, v, k⟩ := h.exceptions
  have p₁ := k x hx [] c (by simpa)
  have p₂ := k y hy [] d (by simpa)
  have p₃ := k z hz [] e (by simpa)
  rw [← c.mem_iff, ← c.mem_iff] at p₁
  rw [← d.mem_iff, ← d.mem_iff] at p₂
  rw [← e.mem_iff, ← e.mem_iff] at p₃
  simp only [List.mem_singleton] at p₁ p₂ p₃
  grind
