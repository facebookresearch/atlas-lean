/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterTransfer

/-!
# Centralization in a normal product with a common subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- Centralizing each of two subgroups modulo a normal subgroup implies centralizing their join
modulo that subgroup. -/
theorem join_mod_normal {S V L Z : Subgroup G} [Z.Normal]
    (hv : ⁅S, V⁆ ≤ Z) (hl : ⁅S, L⁆ ≤ Z) : ⁅S, V ⊔ L⁆ ≤ Z := by
  let q := QuotientGroup.mk' Z
  have test (X Y : Subgroup G) : ⁅X, Y⁆ ≤ Z ↔ Y.map q ≤ centralizer (X.map q : Set (G ⧸ Z)) := by
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm (Y.map q) (X.map q),
      ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  apply (test _ _).mpr
  rw [Subgroup.map_sup]
  exact sup_le ((test _ _).mp hv) ((test _ _).mp hl)

/-- Suppose `A₁ = S ⊔ L` and `B₁ = V ⊔ L`, with `B₁` normal. If both `⁅S, V⁆` and `⁅S, L⁆`
lie in the center of `B₁`, and that center lies in `⁅B₁, B₁⁆`, then `A₁` centralizes the center
of `B₁`. -/
theorem centralization_tail {A₁ B₁ S V L : Subgroup G} [B₁.Normal]
    (hA : A₁ = S ⊔ L) (hB : B₁ = V ⊔ L)
    (hSV : ⁅S, V⁆ ≤ innerCenter B₁) (hSL : ⁅S, L⁆ ≤ innerCenter B₁)
    (hZ : innerCenter B₁ ≤ ⁅B₁, B₁⁆) : ⁅A₁, innerCenter B₁⁆ = ⊥ := by
  have hn : (innerCenter B₁).Normal := by unfold innerCenter; infer_instance
  have hSB : ⁅S, B₁⁆ ≤ innerCenter B₁ := by
    have hg := join_mod_normal hSV hSL
    conv_lhs => rw [hB]
    exact hg
  have rot : ⁅⁅S, B₁⁆, B₁⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (hSB.trans inf_le_right)
  have hd : ⁅⁅B₁, B₁⁆, S⁆ = ⊥ := commutator_commutator_eq_bot_of_rotate
    (by rwa [commutator_comm B₁ S]) rot
  have hs : ⁅S, innerCenter B₁⁆ = ⊥ := by
    rw [commutator_comm]; exact eq_bot_iff.mpr ((commutator_mono hZ le_rfl).trans hd.le)
  have hl : L ≤ B₁ := hB ▸ le_sup_right
  have hL : ⁅L, innerCenter B₁⁆ = ⊥ := by
    rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
    exact (show innerCenter B₁ ≤ centralizer (B₁ : Set G) from inf_le_right).trans
      (Set.centralizer_subset hl)
  rw [hA, commutator_eq_bot_iff_le_centralizer]
  exact sup_le (commutator_eq_bot_iff_le_centralizer.mp hs)
    (commutator_eq_bot_iff_le_centralizer.mp hL)

end HeinekenWitness.Key
