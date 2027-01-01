/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.PrimeLabels

open MathlibExt.GroupTheory.TwoClosedSL MulAction Subgroup

variable {G Ω : Type} [Group G] [MulAction G Ω] {H : Subgroup G}

-- At order three a disagreement gives an explicit pair of nonidentity elements.
example {x y : Ω} {u v : G} (hH : Nat.card H = 3) (hx : Nat.card (stabilizer G x) = 3)
    (hy : Nat.card (stabilizer G y) = 3) (hTx : stabilizer G x ≠ H) (hTy : stabilizer G y ≠ H)
    (hu : u ∈ H) (hv : v ∈ H) (hne : u ≠ v) (h : ∃ g : G, u • x = g • x ∧ v • y = g • y) :
    ∃ d ∈ H, d ≠ 1 ∧ ∃ b ∈ stabilizer G x, b ≠ 1 ∧ zpowers (d * b⁻¹) = stabilizer G y := by
  obtain ⟨g, ex, ey⟩ := h
  obtain ⟨⟨d, b⟩, ⟨⟨hd, hd'⟩, hb, hb'⟩, he⟩ :=
    stabilizer_mem_labelExceptions (by decide) hH hx hy hTx hTy hu hv hne ex ey
  exact ⟨d, hd, hd', b, hb, hb', he⟩

variable [Finite G] {S : Set (Subgroup G)}

-- Equal stabilizers give just one set to avoid.
example {x : Ω} (hH : Nat.card H = 3) (hx : Nat.card (stabilizer G x) = 3)
    (hs : 10 ≤ S.ncard) : ∃ B ∈ S, B ≠ H ∧ B ∉ labelExceptions H (stabilizer G x) := by
  obtain ⟨B, hB, ne, h, -⟩ := exists_label_bridge hH hx hx (S := S) hs
  exact ⟨B, hB, ne, h⟩

-- The bound for two possibly different stabilizers of order seven is strict at 73.
example {x y : Ω} (hH : Nat.card H = 7) (hx : Nat.card (stabilizer G x) = 7)
    (hy : Nat.card (stabilizer G y) = 7) (hs : 74 ≤ S.ncard) :
    ∃ B ∈ S, B ∉ insert H (labelExceptions H (stabilizer G x) ∪
      labelExceptions H (stabilizer G y)) := by
  obtain ⟨B, hB, ne, h, k⟩ := exists_label_bridge hH hx hy (S := S) hs
  exact ⟨B, hB, by simp [ne, h, k]⟩

-- The action may have other orbits. The label realizing the first orbit also fixes its base.
example {α : Ω} {σ : Equiv.Perm Ω} (hfix : σ α = α)
    (hpair : ∀ x y, ∃ g : G, σ x = g • x ∧ σ y = g • y)
    (hp : Nat.card (stabilizer G α) = 3)
    (hn : 13 ≤ (Set.range fun g : G => stabilizer G (g • α)).ncard) :
    ∃ u : G, u • α = α ∧ ∀ g : G, σ (g • α) = u • (g • α) := by
  obtain ⟨u, hu, e⟩ := exists_common_label hfix hpair (by decide) hp (lt_of_lt_of_le (by decide) hn)
  exact ⟨u, mem_stabilizer_iff.mp hu, fun g => e _ (mem_orbit α g)⟩
