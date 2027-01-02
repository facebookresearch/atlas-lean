/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SharedParts

/-!
# The two derived groups centralize one another's centers
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit
open Subgroup hiding commutator
variable {G : Type*} [Group G]

private theorem join_moved {M N Q : Subgroup G} (hm : ⁅M, Q⁆ = M) (hn : ⁅N, Q⁆ = N) :
    ⁅M ⊔ N, Q⁆ = M ⊔ N := by
  have hnormal : Q ≤ normalizer (M ⊔ N : Subgroup G) :=
    (le_inf (le_normalizer_iff_commutator_le_left.mpr hm.le)
    (le_normalizer_iff_commutator_le_left.mpr hn.le)).trans (inf_normalizer_le_normalizer_sup M N)
  exact (le_normalizer_iff_commutator_le_left.mp hnormal).antisymm (sup_le
    (hm.ge.trans (commutator_mono le_sup_left le_rfl))
    (hn.ge.trans (commutator_mono le_sup_right le_rfl)))

/-- The fixed/moved partitions on both sides imply that the first derived group centralizes the
second derived center when the second side is a normal key subgroup and its operators lie in it.
-/
theorem mixed_from_sides {A B K L S V E F : Subgroup G} [B.Normal] (hb : Member B) (hl : L ≤ B)
    (a : Side A B K L S E) (b : Side B A L K V F) : ⁅der A, innerCenter (der B)⁆ = ⊥ := by
  let M := E ⊔ F
  have hS : S ≤ der A := a.cover.ge.trans' le_sup_left
  have hV : V ≤ der B := b.cover.ge.trans' le_sup_left
  have hMA : M ≤ der A := sup_le (a.cover.ge.trans' le_sup_right) b.shared
  have hMB : M ≤ der B := sup_le a.shared (b.cover.ge.trans' le_sup_right)
  have hA : der A = S ⊔ M := (a.cover.le.trans (sup_le_sup_left le_sup_left _)).antisymm
    (sup_le hS hMA)
  have hB : der B = V ⊔ M := (b.cover.le.trans (sup_le_sup_left le_sup_right _)).antisymm
    (sup_le hV hMB)
  have hSV := (commutator_comm S V).trans_le ((commutator_mono le_rfl hS).trans b.plus)
  have hMV := (commutator_comm M V).trans_le ((commutator_mono le_rfl hMA).trans b.plus)
  exact key_mixed_conditional A B hb S V M L hA hB hSV hMV
    ((commutator_mono le_rfl hMB).trans a.plus)
    ((commutator_comm L S).trans_le a.fixed) hl (join_moved a.other b.own)

/-- The common part can be taken to be the join of the moved genuine copies from both sides.
Both Sylow slices generate it by commutators; no equality of arbitrary action-commutator
subgroups is required. -/
theorem cross_center [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (Q : Sylow 5 G) : ⁅der A, innerCenter (der B)⁆ = ⊥ := by
  obtain ⟨a, h⟩ := actual_family A B ha hb ht Q
  obtain ⟨b, k⟩ := actual_family B A hb ha ((sup_comm B A).trans ht) Q
  exact mixed_from_sides hb inf_le_right (split_side A B ha hb Q a h) (split_side B A hb ha Q b k)

end HeinekenWitness.Copies
