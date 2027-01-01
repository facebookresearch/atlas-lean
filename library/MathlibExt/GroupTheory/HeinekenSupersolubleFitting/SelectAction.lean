/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakFullPreimages
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.BlockFive
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ActionDichotomy

/-!
# Determining which of a key group's original factors are moved
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
open scoped commutatorElement IsMulCommutative Pointwise
variable {G : Type*} [Group G]

/-- A copy of `P` and a commuting, disjoint central complement give the product equivalence
whose second-axis subgroup is exactly the given complement. -/
noncomputable def identify {W U D : Subgroup G} (w : W ≃* P) (hWU :
    Commuting W U) (hd : Disjoint W U)
    (hD : D = W ⊔ U) : D ≃* P × U := by
  let m := W.subtype.noncommCoprod U.subtype (fun a b => hWU _ a.property _ b.property)
  have hi : Function.Injective m := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨W.subtype_injective, U.subtype_injective, by simpa only [range_subtype] using hd⟩
  have hr : m.range = D := (MonoidHom.noncommCoprod_range _ _ _).trans (by rw [range_subtype,
    range_subtype, ← hD])
  exact ((MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hr)).symm.trans
    (w.prodCongr (MulEquiv.refl _))

/-- The commutators with a five-subgroup either vanish on the quotient factor or generate it.
Here the action is the conjugation action on the given full preimage, not an arbitrary quotient
action. -/
theorem active_or_trivial {D U Q Z : Subgroup G} [D.Normal] (e : D ≃* P × U) (hU : Elementary U)
    (hz : innerCenter D = Z) (hq : IsPGroup 5 Q) : ⁅D, Q⁆ ≤ Z ∨ D ≤ ⁅D, Q⁆ ⊔ Z := by
  have habU : IsMulCommutative U := ⟨⟨fun u v => Subtype.ext (hU.1 _ u.property _ v.property).eq⟩⟩
  let p := toPQ.comp ((MonoidHom.fst P U).comp e.toMonoidHom)
  have hsur : Function.Surjective p :=
    (QuotientGroup.mk'_surjective _).comp (Prod.fst_surjective.comp e.surjective)
  have ker (v : D) : p v = 1 ↔ v.val ∈ Z := by
    rw [← hz]; change toPQ (e v).1 = 1 ↔ _; constructor
    · intro h
      have h' : e v ∈ center (P × U) := by rw [Subgroup.center_prod]; exact
        ⟨(QuotientGroup.eq_one_iff _).mp h, mem_center_iff.mpr (fun u => mul_comm u _)⟩
      exact ⟨v.property, mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val (e.injective
        ((map_mul e _ _).trans ((mem_center_iff.mp h' (e ⟨y, hy⟩)).trans (map_mul e _ _).symm)))⟩
    · rintro ⟨_, h⟩
      have h' : v ∈ center D := mem_center_iff.mpr (fun w =>
        Subtype.ext (mem_centralizer_iff.mp h w w.property))
      have he : e v ∈ center (P × U) := (map_center_eq e) ▸ (mem_map_of_mem e.toMonoidHom h')
      rw [Subgroup.center_prod] at he; exact (QuotientGroup.eq_one_iff _).mpr he.1
  let a := (MulAut.congr e).toMonoidHom.comp ((MulAut.conjNormal (H := D)).comp Q.subtype)
  let f := induced.comp a
  have eq (g : Q) (d : D) : f g (p d) = p (MulAut.conjNormal g.val d) := by
    have h := ((projected_aut (a g)).choose_spec (e d)).symm
    change f g (p d) = toPQ (e (MulAut.conjNormal g.val (e.symm (e d)))).1 at h
    rwa [e.symm_apply_apply] at h
  let K := ⁅D, Q⁆
  let Y := K.subgroupOf D
  have hact (g : Q) (d : D) : f g (p d) * (p d)⁻¹ = p (MulAut.conjNormal g.val d * d⁻¹) := by
    rw [eq, map_mul, map_inv]
  have hp := hq.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hl : f.range ≤ descend.range := by
    rintro _ ⟨v, rfl⟩; exact ⟨(projected_aut (a v)).choose, rfl⟩
  rcases quotient_dichotomy f.range hp hl with ht | hm
  · left; rw [commutator_comm]; apply commutator_le.mpr
    intro g hg d hd
    apply (ker (MulAut.conjNormal g (⟨d, hd⟩ : D) * ⟨d, hd⟩⁻¹)).mp
    rw [← hact ⟨g, hg⟩]; have hfg : f ⟨g, hg⟩ = 1 :=
      mem_bot.mp (ht ▸ (show f ⟨g, hg⟩ ∈ f.range from ⟨_, rfl⟩))
    rw [hfg]; exact mul_inv_cancel _
  · right
    have htop : Y.map p = ⊤ := hm _ (by
      rintro _ ⟨g, rfl⟩ x; obtain ⟨d, rfl⟩ := hsur x
      exact ⟨_, ((commutator_comm Q D).le (commutator_mem_commutator g.property d.property) :
        ⁅g.val, d.val⁆ ∈ K), (hact g d).symm⟩)
    intro d hd
    obtain ⟨w, hw, he⟩ := (show p ⟨d, hd⟩ ∈ Y.map p from htop.symm ▸ mem_top _)
    let v : D := ⟨d, hd⟩
    have hz' := (ker (w⁻¹ * v)).mp (by rw [map_mul, map_inv, show p w = p v from he,
      inv_mul_cancel])
    have hmem := (K ⊔ Z).mul_mem ((show K ≤ K ⊔ Z from le_sup_left) hw)
      ((show Z ≤ K ⊔ Z from le_sup_right) hz')
    change w.val * (w.val⁻¹ * d) ∈ K ⊔ Z at hmem
    rwa [mul_inv_cancel_left] at hmem

end HeinekenWitness.Select
