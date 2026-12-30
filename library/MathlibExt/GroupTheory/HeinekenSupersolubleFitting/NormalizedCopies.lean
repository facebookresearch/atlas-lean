/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.InvariantGraph
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ProductDerived

/-!
# Sylow-stable embedded copies over the individually stable axes
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Orbit Remak
open Subgroup hiding commutator
open scoped IsMulCommutative
variable {G : Type*} [Group G]

/-- A five-subgroup normalizing a full preimage isomorphic to `P × U`, with `U` elementary,
stabilizes a copy of `P` generating the preimage together with its center. -/
theorem normalized_copy [Finite G] (D U Z Q : Subgroup G) (hQ : IsPGroup 5 Q) (hn :
    Q ≤ normalizer D)
    (e : D ≃* P × U) (hu : Elementary U) (hz : innerCenter D = Z) :
    ∃ W : Subgroup G, Nonempty (W ≃* P) ∧ Q ≤ normalizer W ∧ W ⊔ Z = D := by
  have abU : IsMulCommutative U := ⟨⟨fun a b => Subtype.ext (hu.1 _ a.property _ b.property).eq⟩⟩
  let op := D.normalizerMonoidHom.comp (inclusion hn)
  let a := (MulAut.congr e).toMonoidHom.comp op
  obtain ⟨f, hf⟩ := invariant_graph (fun x : U => Subtype.ext (hu.2 _ x.property)) hQ a
  let k := (MonoidHom.id P).prod f
  let m := D.subtype.comp e.symm.toMonoidHom
  let K := (graph f).map m
  have hr : (m.comp k).range = K := MonoidHom.range_comp _ _
  have hi : Function.Injective (m.comp k) :=
    D.subtype_injective.comp (e.symm.injective.comp (fun _ _ h => congrArg Prod.fst h))
  have hK : K ≤ D := fun _ ⟨v, _, hv⟩ => hv ▸ (e.symm v).property
  have im : Function.Injective m := D.subtype_injective.comp e.symm.injective
  have point (v : P × U) : m v ∈ K ↔ v ∈ graph f := mem_map_iff_mem (f := m) im
  have fixed (g : Q) (v : P × U) : a g v ∈ graph f ↔ v ∈ graph f := by
    conv_lhs => rw [← hf g]
    exact mem_map_iff_mem (f := (a g).toMonoidHom) (a g).injective
  have inter (g : Q) (v : P × U) : m (a g v) = MulAut.conj g.val (m v) := by
    change (e.symm (e (op g (e.symm v)))).val = _; rw [e.symm_apply_apply]; rfl
  refine ⟨K, ⟨(MulEquiv.subgroupCongr hr.symm).trans (MonoidHom.ofInjective hi).symm⟩, ?_, ?_⟩
  · intro g hg; apply mem_normalizer_iff.mpr; intro x
    constructor
    · rintro ⟨v, hv, rfl⟩; change MulAut.conj g (m v) ∈ K
      rw [← inter ⟨g, hg⟩]; exact (point _).mpr ((fixed ⟨g, hg⟩ v).mpr hv)
    · rintro ⟨v, hv, he⟩; let t := (a ⟨g, hg⟩).symm v
      have ht : a ⟨g, hg⟩ t = v := (a ⟨g, hg⟩).apply_symm_apply v
      refine ⟨t, (fixed _ _).mp (ht.symm ▸ hv), (MulAut.conj g).injective ?_⟩
      rw [← inter ⟨g, hg⟩, ht]; exact he
  · refine le_antisymm (sup_le hK (hz.ge.trans inf_le_left)) ?_
    intro x hx; let v := e (⟨x, hx⟩ : D)
    let t : P × U := (1, (f v.1)⁻¹ * v.2)
    have ht : t ∈ center (P × U) := by rw [Subgroup.center_prod]; exact ⟨(center P).one_mem,
      mem_center_iff.mpr fun z => mul_comm z _⟩
    have hcen : e.symm t ∈ center D := (map_center_eq e.symm) ▸ mem_map_of_mem e.symm.toMonoidHom ht
    have hZ : m t ∈ Z := hz ▸ (show m t ∈ innerCenter D from ⟨(e.symm t).property,
      mem_centralizer_iff.mpr
      fun y hy => congrArg Subtype.val (mem_center_iff.mp hcen ⟨y, hy⟩)⟩)
    have he : k v.1 * t = v := Prod.ext (mul_one _) (mul_inv_cancel_left _ _)
    have hgen : m (k v.1) * m t = x := (map_mul m _ _).symm.trans ((congrArg m he).trans
      (congrArg Subtype.val (e.symm_apply_apply _)))
    exact hgen ▸ (K ⊔ Z).mul_mem ((show K ≤ _ from le_sup_left) ⟨_, ⟨_, rfl⟩,
      rfl⟩) ((show Z ≤ K ⊔ Z from le_sup_right) hZ)

end HeinekenWitness.Copies
