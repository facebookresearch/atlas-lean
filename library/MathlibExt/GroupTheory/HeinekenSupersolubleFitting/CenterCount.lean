/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.PowersJoin
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectLine

/-!
# Counting the original factors and recognizing their central lines by eleventh powers
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Remak Select
open Subgroup hiding commutator
variable {G : Type*} [Group G]

/-- The order of the join of disjoint, elementwise commuting subgroups is the product of their
orders. -/
theorem card_product {D E : Subgroup G} (hc : Commuting D E) (hd : Disjoint D E) :
    Nat.card (D ⊔ E : Subgroup G) = Nat.card D * Nat.card E := by
  let f := D.subtype.noncommCoprod E.subtype (fun x y => hc x.val x.property y.val y.property)
  have hi : Function.Injective f := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨D.subtype_injective, E.subtype_injective, by simp only [range_subtype]; exact hd⟩
  have hr : f.range = D ⊔ E := (MonoidHom.noncommCoprod_range _ _ _).trans (by rw [range_subtype,
    range_subtype])
  exact (Nat.card_congr ((MonoidHom.ofInjective hi).trans
    (MulEquiv.subgroupCongr hr)).toEquiv).symm.trans (Nat.card_prod _ _)

private theorem origin_count (h : Member G) {Y C : Subgroup G} (k : Factors G Y C) :
    Y ≤ Key.R G ∧ (innerCenter Y ⊓ ⁅Y, Y⁆ ≤ J G → C ≤ J G → ∃ n : ℕ,
      Nat.card (Y.map pr) = Nat.card PQ ^ n ∧ Nat.card C = Nat.card (center G) * 11 ^ n ∧
        C ≤ center G ⊔ powers Y) := by
  induction k with
  | start =>
    refine ⟨inf_le_left, fun _ _ => ⟨0, by rw [QuotientGroup.map_mk'_self, card_bot,
      pow_zero], by simp, le_sup_left⟩⟩
  | @append Y C D W U _ hn jD dR hw hu hD hdis hd hcross hind ih =>
    refine ⟨sup_le dR ih.1, fun ha hC => ?_⟩
    obtain ⟨n, hy, hc, hp⟩ := ih.2 (subanchor (sup_comm D Y ▸ ha) ih.1
      ((commutator_comm Y D).trans_le hcross)) (le_sup_right.trans hC)
    have zD := (local_center hD dR hu hw (subanchor ha dR hcross)).antisymm
      (le_inf jD (inf_le_right.trans (Set.centralizer_subset dR)))
    have wD : W ≤ D := hD ▸ le_sup_left
    let e := identify hw.some (fun x hx _ hz => mem_centralizer_iff.mp (hu hz).2 x
      (dR (wD hx))) hdis hD
    obtain ⟨hl, p, hr, he⟩ := line_power e (elementary_le (derived_center_elementary h) hu) zD
    have lc : Commuting (lineOf D) C := fun x hx _ hz => mem_centralizer_iff.mp
      (hC ((show C ≤ lineOf D ⊔ C from le_sup_right) hz)).2 _ hx.2.1
    have hq : ⁅D.map pr, Y.map pr⁆ = ⊥ := by
      rw [← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']; exact hcross
    have hdd : Disjoint (D.map pr) (Y.map pr) := by
      rw [disjoint_iff_inf_le]; rintro _ ⟨⟨d, h₁, rfl⟩, ⟨y, h₂, ey⟩⟩
      have h₃ : d ∈ (Y.map pr).comap pr := ⟨y, h₂, ey⟩
      rw [comap_map_eq_self ((QuotientGroup.ker_mk' (J G)).le.trans
        (hd.symm.trans_le inf_le_right))] at h₃
      exact (QuotientGroup.eq_one_iff _).mpr (hd ▸ (show d ∈ D ⊓ Y from ⟨h₁, h₃⟩))
    have cardD : Nat.card (D.map pr) = Nat.card PQ := by
      let r := pr.subgroupMap D
      let t := toPQ.comp ((MonoidHom.fst P U).comp e.toMonoidHom)
      have sur := (QuotientGroup.mk'_surjective (center P)).comp
        (Prod.fst_surjective.comp e.surjective)
      have ker : r.ker = t.ker := by
        ext x
        change (r x = 1) ↔ toPQ (e x).1 = 1
        rw [Subtype.ext_iff]; change (pr x.val = 1) ↔ _
        rw [show (pr x.val = 1) ↔ x.val ∈ J G from QuotientGroup.eq_one_iff _, ← zD]
        have abU : IsMulCommutative U :=
          ⟨⟨fun x y => Subtype.ext (mem_centralizer_iff.mp (hu y.property).2 _ (hu x.property).1)⟩⟩
        have point : x.val ∈ innerCenter D ↔ x ∈ center D :=
          ⟨fun h => mem_center_iff.mpr fun y => Subtype.ext
            (mem_centralizer_iff.mp h.2 _ y.property),
          fun h => ⟨x.property, mem_centralizer_iff.mpr fun y hy =>
            congrArg Subtype.val (mem_center_iff.mp h ⟨y, hy⟩)⟩⟩
        rw [point, ← mem_map_iff_mem (f := e.toMonoidHom) e.injective,
          show (center D).map e.toMonoidHom = center (P×U) from map_center_eq e,
            Subgroup.center_prod]
        exact ⟨fun h => (QuotientGroup.eq_one_iff _).mpr h.1,
          fun h => ⟨(QuotientGroup.eq_one_iff _).mp h,
          mem_center_iff.mpr (fun y => (abU.is_comm.comm y _))⟩⟩
      exact Nat.card_congr (((QuotientGroup.quotientKerEquivOfSurjective r
        (pr.subgroupMap_surjective _)).symm.trans
        (QuotientGroup.quotientMulEquivOfEq ker)).trans
          (QuotientGroup.quotientKerEquivOfSurjective t sur)).toEquiv
    refine ⟨n + 1, by rw [Subgroup.map_sup, card_product (commuting_iff.mpr hq) hdd,
      cardD, hy, pow_succ'],
      by rw [card_product lc hind, hl, hc, pow_succ]; ac_rfl,
        sup_le ?_ (hp.trans (sup_le_sup_left (powers_mono le_sup_right) _))⟩
    rw [← hr]; rintro _ ⟨x, rfl⟩; rw [he]; exact (show powers (D ⊔ Y) ≤ center G ⊔ powers
      (D ⊔ Y) from le_sup_right)
      (power_mem ((show D ≤ D ⊔ Y from le_sup_left) x.property))

/-- For a key group with `n` quotient factors the derived center has order `|Z(G)| * 11^n` and is
generated by the whole-group center and the derived group's power subgroup. -/
theorem key_center_count (h : Member G) : ∃ n : ℕ, Nat.card (bar G) = Nat.card PQ ^ n ∧
    Nat.card (J G) = Nat.card (center G) * 11 ^ n ∧ J G ≤ center G ⊔ powers (Key.R G) :=
  (origin_count h h.factors).2 inf_le_left le_rfl

end HeinekenWitness.Copies
