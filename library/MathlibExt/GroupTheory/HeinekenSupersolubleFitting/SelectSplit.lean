/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectCenter

/-!
# Constructing copies and complements inside the intersections with the chosen derived group
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
open scoped IsMulCommutative
variable {G : Type*} [Group G]

private theorem ab_center {x : P} (h : x ∈ center P) : abCoords x = 1 := by
  rw [center_P] at h; obtain ⟨v, rfl⟩ := h
  change Multiplicative.ofAdd (0, red (central v.toAdd)) = (1 : Multiplicative (F × F))
  rw [red_central]; rfl

/-- If `V` covers a full block modulo the derived center, its intersection with the block splits
as a copy of `P` times a complement in the restricted center. -/
theorem restrict_split {V D U : Subgroup G} (hV : V ≤ Key.R G) (jD : J G ≤ D)
    (hgen : D ≤ V ⊔ J G) (e : D ≃* P × U) (hU : Elementary U) (zD : innerCenter D = J G) :
    ∃ W U' : Subgroup G, Nonempty (W ≃* P) ∧ U' ≤ V ⊓ J G ∧ W ⊔ U' = V ⊓ D ∧ Disjoint W U' := by
  let E := V ⊓ D
  let X := (E.subgroupOf D).map e.toMonoidHom
  let g : E ≃* X := (subgroupOfEquivOfLe (show E ≤ D from inf_le_right)).symm.trans
    (e.subgroupMap _)
  let r := (MonoidHom.fst P U).comp X.subtype
  have hcomm : Commuting V (J G) := fun v hv _ hz => mem_centralizer_iff.mp hz.2 v (hV hv)
  have hsur (p : P) : ∃ w ∈ r.range, abCoords w = abCoords p := by
    let d := e.symm (p, (1 : U))
    obtain ⟨a, ha, z, hz, he⟩ := decompose_join hcomm (hgen d.property)
    have hd : a ∈ D := by
      rw [← mul_inv_cancel_right a z, he]; exact D.mul_mem d.property (D.inv_mem (jD hz))
    let v : E := ⟨a, ha, hd⟩
    let t : D := ⟨z, jD hz⟩
    have ht : t ∈ center D := mem_center_iff.mpr (fun x =>
      Subtype.ext (mem_centralizer_iff.mp (zD.ge hz).2 _ x.property))
    have htz : e t ∈ center (P × U) := (map_center_eq e) ▸ mem_map_of_mem e.toMonoidHom ht
    rw [Subgroup.center_prod] at htz
    have hh : e (⟨a, hd⟩ : D) * e t = (p, 1) := (map_mul e _ _).symm.trans
      ((congrArg e (show (⟨a, hd⟩ : D) * t = d from Subtype.ext he)).trans (e.apply_symm_apply _))
    have h₁ : r (g v) * (e t).1 = p := congrArg Prod.fst hh
    refine ⟨r (g v), ⟨_, rfl⟩, ?_⟩; rw [← h₁, map_mul, ab_center htz.1, mul_one]
  obtain ⟨a, ha, hb⟩ := hsur b
  obtain ⟨s, hs, hc⟩ := hsur c
  have hb' : (a.b, red a.t) = (2, 0) := congrArg Multiplicative.toAdd hb
  have hc' : (s.b, red s.t) = (0, 1) := congrArg Multiplicative.toAdd hc
  have hr := MonoidHom.range_eq_top.mp (normalized_generate (Prod.mk.inj hb').2 (Prod.mk.inj hb').1
    (Prod.mk.inj hc').2 r.range ha hs)
  have habU : IsMulCommutative U := ⟨⟨fun u v => Subtype.ext (hU.1 _ u.property _ v.property).eq⟩⟩
  obtain ⟨f, hf⟩ := split_projection (fun u : U => Subtype.ext (hU.2 _ u.property)) X hr
  let M := X.comap (MonoidHom.inr P U)
  let F : E ≃* P × M := g.trans f
  let l := E.subtype.comp (F.symm.toMonoidHom.comp (MonoidHom.inl P M))
  let j := E.subtype.comp (F.symm.toMonoidHom.comp (MonoidHom.inr P M))
  have il : Function.Injective l :=
    fun _ _ h => congrArg Prod.fst (F.symm.injective (Subtype.ext h))
  refine ⟨l.range, j.range, ⟨(MonoidHom.ofInjective il).symm⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    let w : E := F.symm (1, v)
    let a : D := ⟨w.val, w.property.2⟩
    have he : (e a).1 = 1 := (hf (g w)).symm.trans (congrArg Prod.fst (F.apply_symm_apply (1, v)))
    have hcen : e a ∈ center (P × U) := by
      rw [Subgroup.center_prod]; exact ⟨he.symm ▸ (center P).one_mem,
        mem_center_iff.mpr (fun z => mul_comm z _)⟩
    have hz : a ∈ center D := mem_center_iff.mpr fun v => e.injective
      ((map_mul e _ _).trans ((mem_center_iff.mp hcen (e v)).trans (map_mul e _ _).symm))
    exact ⟨w.property.1, zD ▸ (show a.val ∈ innerCenter D from ⟨a.property, mem_centralizer_iff.mpr
      fun v hv => congrArg Subtype.val (mem_center_iff.mp hz ⟨v, hv⟩)⟩)⟩
  · apply le_antisymm (sup_le (fun _ ⟨_, hx⟩ => hx ▸ (F.symm _).property) (fun _ ⟨_,
      hx⟩ => hx ▸ (F.symm _).property))
    intro x hx; let y : E := ⟨x, hx⟩
    have hm := (l.range ⊔ j.range).mul_mem ((show l.range ≤ _ from le_sup_left) ⟨(F y).1, rfl⟩)
      ((show j.range ≤ l.range ⊔ j.range from le_sup_right) ⟨(F y).2, rfl⟩)
    have ht : (((F y).1, (1 : M)) : P × M) * (1, (F y).2) = F y := by simp
    have he : l (F y).1 * j (F y).2 = x := congrArg E.subtype
      ((map_mul F.symm ((F y).1, 1) (1, (F y).2)).symm.trans ((congrArg F.symm ht).trans
        (F.symm_apply_apply y)))
    exact he ▸ hm
  · rw [disjoint_iff_inf_le]; rintro _ ⟨⟨a, rfl⟩, ⟨u, hu⟩⟩
    have he : (1, u) = (a, (1 : M)) := F.symm.injective (Subtype.ext hu)
    rw [← show 1 = a from congrArg Prod.fst he, map_one]; rfl

end HeinekenWitness.Select
