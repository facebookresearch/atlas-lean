/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CentralizationTail

/-!
# The Hall–Witt argument for the common moved subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- The three-subgroups lemma applied in the quotient by a normal subgroup. -/
theorem rotate_mod {D E F Z : Subgroup G} [Z.Normal]
    (h₁ : ⁅⁅E, F⁆, D⁆ ≤ Z) (h₂ : ⁅⁅F, D⁆, E⁆ ≤ Z) : ⁅⁅D, E⁆, F⁆ ≤ Z := by
  let q := QuotientGroup.mk' Z
  have h (U V W : Subgroup G) : ⁅⁅U, V⁆, W⁆ ≤ Z ↔ ⁅⁅U.map q, V.map q⁆, W.map q⁆ = ⊥ := by
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  exact (h _ _ _).mpr (commutator_commutator_eq_bot_of_rotate ((h _ _ _).mp h₁) ((h _ _ _).mp h₂))

/-- The second term of the upper central series of a subgroup, embedded in the ambient group. -/
abbrev secondInside (B : Subgroup G) := (upperCentralSeries B 2).map B.subtype

private theorem le_secondInside {D B : Subgroup G} (hDB : D ≤ B) (hc : ⁅D, B⁆ ≤ innerCenter B) :
    D ≤ secondInside B := by
  intro d hd
  refine ⟨⟨d, hDB hd⟩, mem_upperCentralSeries_succ_iff.mpr (fun b => ?_), rfl⟩
  rw [upperCentralSeries_one]
  apply mem_center_iff.mpr
  intro y
  exact Subtype.ext (mem_centralizer_iff.mp (hc
    (commutator_mem_commutator hd b.property)).2 y y.property)

private theorem mixed_zero {D E A : Subgroup G} (hd : D ≤ innerCenter A) (he :
    E ≤ A) : ⁅D, E⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr ((hd.trans inf_le_right).trans
    (Set.centralizer_subset he))

/-- Assuming the plus/moved partition bounds, the second center action, and perfectness of the
shared subgroup for this action, the plus/moved commutator is central on the other side. -/
theorem plus_moved {A B S V L Q : Subgroup G} [B.Normal] (hB : B = V ⊔ L)
    (hSV : ⁅S, V⁆ ≤ innerCenter B) (hLV : ⁅L, V⁆ ≤ innerCenter B)
    (hSL : ⁅S, L⁆ ≤ innerCenter A) (hQS : ⁅Q, S⁆ ≤ innerCenter A) (hLA : L ≤ A)
    (hact : ⁅secondInside B, Q⁆ ≤ innerCenter B) (hgen : ⁅L, Q⁆ = L) : ⁅S, L⁆ ≤ innerCenter B := by
  have hn : (innerCenter B).Normal := by unfold innerCenter; infer_instance
  have hLB : L ≤ B := hB ▸ le_sup_right
  have hV : ⁅⁅S, L⁆, V⁆ ≤ innerCenter B := rotate_mod
    ((commutator_mono hLV le_rfl).trans (commutator_le_left _ _))
    ((commutator_mono ((commutator_comm V S).trans_le hSV) le_rfl).trans (commutator_le_left _ _))
  have hL : ⁅⁅S, L⁆, L⁆ = ⊥ := mixed_zero hSL hLA
  have hDB : ⁅S, L⁆ ≤ B := (commutator_mono le_rfl hLB).trans (commutator_le_right _ _)
  have h₂ : ⁅S, L⁆ ≤ secondInside B := le_secondInside hDB (by
    conv_lhs => rw [hB]
    exact join_mod_normal hV (hL.trans_le bot_le))
  have hfinal : ⁅⁅L, Q⁆, S⁆ ≤ innerCenter B := rotate_mod ((mixed_zero hQS hLA).trans_le bot_le)
    ((commutator_mono h₂ le_rfl).trans hact)
  rwa [hgen, commutator_comm L S] at hfinal

end HeinekenWitness.Key
