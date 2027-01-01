/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.FullPreimageAction
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterBlocks

/-!
# A group of external operators stabilizing each full preimage fixes the second center
modulo the common center.
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped IsMulCommutative commutatorElement Pointwise
variable {G : Type*} [Group G]

private theorem point_near {D Z : Subgroup G} (hz : innerCenter D = Z) {x : G} (hx : x ∈ D)
    (hn : Near D Z x) : (⟨x, hx⟩ : D) ∈ upperCentralSeries D 2 := by
  apply mem_upperCentralSeries_succ_iff.mpr
  intro y
  rw [upperCentralSeries_one]
  have hc := hn y.val y.property
  rw [← hz] at hc
  exact mem_center_iff.mpr (fun w => Subtype.ext (mem_centralizer_iff.mp hc.2 w.val w.property))

private theorem local_external {D U Z Q : Subgroup G} (hz : innerCenter D = Z)
    (e : D ≃* P × U) (hU : Elementary U) (norm : Q ≤ normalizer D)
    {x : G} (hx : x ∈ D) (hn : Near D Z x) (g : G) (hg : g ∈ Q) : ⁅g, x⁆ ∈ Z := by
  have habU : IsMulCommutative U := ⟨⟨fun u v => Subtype.ext (hU.1 _ u.property _ v.property).eq⟩⟩
  let a := D.normalizerMonoidHom ⟨g, norm hg⟩
  let v : D := ⟨x, hx⟩
  have h := full_preimage_fixes e (fun u => Subtype.ext (hU.2 _ u.property)) a v
    (point_near hz hx hn)
  have hm : a v * v⁻¹ ∈ center D := (QuotientGroup.eq_one_iff _).mp (by
    change (QuotientGroup.mk' (center D)) (a v * v⁻¹) = 1; rw [map_mul, map_inv, h, mul_inv_cancel])
  rw [← hz]
  refine ⟨(a v * v⁻¹).property, mem_centralizer_iff.mpr (fun y hy => ?_)⟩
  exact congrArg Subtype.val (mem_center_iff.mp hm ⟨y, hy⟩)

/-- A finite generating family of actual individually stabilized full preimages. Unlike `Member`,
this is relative to an external group `Q` and records exactly the required invariance. -/
inductive StableFull (Z Q : Subgroup G) : Subgroup G → Prop where
  /-- The empty family generates the central subgroup `Z`. -/
  | start : StableFull Z Q Z
  /-- Extend the family by a normalized full preimage commuting with the previous join modulo `Z`.
  -/
  | add {Y D U : Subgroup G} : StableFull Z Q Y → innerCenter D = Z → Nonempty (D ≃* P × U) →
      Elementary U → Q ≤ normalizer D → ⁅D, Y⁆ ≤ Z → StableFull Z Q (D ⊔ Y)

private theorem external_fixed {Z Q Y : Subgroup G} [Z.Normal] (h : StableFull Z Q Y) :
    Z ≤ Y ∧ ∀ x ∈ Y, Near Y Z x → ∀ g ∈ Q, ⁅g, x⁆ ∈ Z := by
  let q := QuotientGroup.mk' Z
  have test (x g : G) : ⁅g, x⁆ ∈ Z ↔ Commute (q g) (q x) := by
    rw [← commutatorElement_eq_one_iff_commute,
      ← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).symm
  induction h with
  | start =>
    refine ⟨le_rfl, fun x hx _ g _ => (test _ _).mpr ?_⟩
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]; exact Commute.one_right _
  | @add Y D U _ hz e hu norm hdy ih =>
    refine ⟨ih.1.trans le_sup_right, fun x hx hn g hg => ?_⟩
    have hnorm := le_normalizer_iff_commutator_le_right.mpr (hdy.trans ih.1)
    have hx' : x ∈ (↑D : Set G) * ↑Y := by rwa [← coe_mul_of_left_le_normalizer_right D Y hnorm]
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    obtain ⟨ha', hb'⟩ := near_sep hdy ha hb hn
    apply (test _ _).mpr
    rw [map_mul]
    exact ((test _ _).mp (local_external hz e.some hu norm ha ha' g hg)).mul_right
      ((test _ _).mp (ih.2 b hb hb' g hg))

/-- Operators individually stabilizing the full preimages centralize the second center modulo the
common center. -/
theorem external_second_action {Z Q A : Subgroup G} [Z.Normal] (hZ : innerCenter A = Z)
    (h : StableFull Z Q A) : ⁅secondInside A, Q⁆ ≤ Z := by
  rw [commutator_comm]; apply commutator_le.mpr
  rintro g hg _ ⟨a, ha, rfl⟩
  apply (external_fixed h).2 a.val a.property _ g hg
  intro y hy
  have hh := mem_upperCentralSeries_succ_iff.mp ha (⟨y, hy⟩ : A)
  rw [upperCentralSeries_one] at hh
  rw [← hZ]
  exact ⟨(⁅a, (⟨y, hy⟩ : A)⁆ : A).property, mem_centralizer_iff.mpr (fun w hw =>
    congrArg Subtype.val (mem_center_iff.mp hh ⟨w, hw⟩))⟩

end HeinekenWitness.Key
