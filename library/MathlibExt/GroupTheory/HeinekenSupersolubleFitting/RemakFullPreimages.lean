/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakStableAxes
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SubdirectSplit

/-!
# Full preimages of the invariant quotient factors split off their central complements
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key
open Subgroup hiding commutator
open scoped IsMulCommutative
variable {G : Type*} [Group G]

private theorem with_central_complement (h : Member G) (W : Subgroup G) (hw : W ≤ Key.R G) :
    ∃ U : Subgroup G, U ≤ J G ∧ W ⊔ U = W ⊔ J G ∧ Disjoint W U ∧
      Nonempty (↥(W ⊔ J G : Subgroup G) ≃* W × U) := by
  let Z := J G
  have eZ := derived_center_elementary h
  have instAb : IsMulCommutative Z := ⟨⟨fun x y => Subtype.ext (eZ.1 _ x.property _ y.property).eq⟩⟩
  let K := W.subgroupOf Z
  obtain ⟨p, hp⟩ := elementary_retraction (fun x : Z => Subtype.ext (eZ.2 _ x.property)) K
  let U := p.ker.map Z.subtype
  have hu : U ≤ Z := map_subtype_le _
  have hdis : Disjoint W U := by
    rw [disjoint_iff_inf_le]; rintro _ ⟨hw, ⟨z, hz, rfl⟩⟩
    let v : K := ⟨z, hw⟩
    have hh : v = 1 := (hp v).symm.trans hz
    exact congrArg (fun t : K => t.val.val) hh
  have hgen : W ⊔ U = W ⊔ Z := by
    refine le_antisymm (sup_le_sup_left hu _) (sup_le le_sup_left ?_)
    intro x hx
    let z : Z := ⟨x, hx⟩
    let u : Z := (p z).val⁻¹ * z
    have hup : u ∈ p.ker := by change p ((p z).val⁻¹ * z) = 1; rw [map_mul, map_inv,
      hp, inv_mul_cancel]
    have hm := (W ⊔ U).mul_mem ((show W ≤ W ⊔ U from le_sup_left) (p z).property)
      ((show U ≤ W ⊔ U from le_sup_right) ⟨u, hup, rfl⟩)
    change ((p z).val.val * (((p z).val)⁻¹ * z).val) ∈ W ⊔ U at hm
    simpa only [coe_mul, coe_inv, mul_inv_cancel_left] using hm
  have hcomm (w : W) (u : U) : Commute w.val u.val :=
    mem_centralizer_iff.mp (hu u.property).2 _ (hw w.property)
  let m := W.subtype.noncommCoprod U.subtype hcomm
  have hm : Function.Injective m := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨W.subtype_injective, U.subtype_injective, by simpa only [range_subtype] using hdis⟩
  have hr : m.range = W ⊔ Z := (MonoidHom.noncommCoprod_range W.subtype U.subtype hcomm).trans
    (by rw [range_subtype, range_subtype, hgen])
  exact ⟨U, hu, hgen, hdis, ⟨((MonoidHom.ofInjective hm).trans (MulEquiv.subgroupCongr hr)).symm⟩⟩

/-- The full preimage of a coordinate axis in the ambient group. -/
abbrev cls {G : Type*} [Group G] {n : ℕ} (e : V (Fin n) ≃* bar G) (i : Fin n) :=
  (((axis i).map e.toMonoidHom).map (bar G).subtype).comap pr

/-- A direct product presentation of the quotient, invariant as a set under the given five-group,
with genuine `P`-copies and central complements inside every full preimage. -/
theorem key_full_preimages {Q : Type*} [Group Q] (h : Member G) (hQ : IsPGroup 5 Q) (ρ :
    Q →* MulAut (bar G)) :
    ∃ (n : ℕ) (E : V (Fin n) ≃* bar G),
      (∀ i : Fin n, ∃ W U : Subgroup G, Nonempty (W ≃* P) ∧ U ≤ J G ∧
        W ⊔ U = cls E i ∧ Disjoint W U ∧ Nonempty (cls E i ≃* W × U)) ∧
      ∀ g i, ∃ j, ((axis i).map E.toMonoidHom).map (ρ g).toMonoidHom = (axis j).map E.toMonoidHom :=
        by
  obtain ⟨n, E, l, hl, hstab⟩ := key_stable_axes h hQ ρ
  refine ⟨n, E, fun i => ?_, hstab⟩
  let W := (l i).range
  have heq : W.map pr = ((axis i).map E.toMonoidHom).map (bar G).subtype := by
    ext x; constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨toPQ v, rfl⟩, rfl⟩, (hl i).2.2 v⟩
    · rintro ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩; obtain ⟨v, rfl⟩ :=
        QuotientGroup.mk'_surjective (center P) u
      exact ⟨_, ⟨v, rfl⟩, ((hl i).2.2 v).symm⟩
  have hcls : cls E i = W ⊔ J G := by rw [cls, ← heq, comap_map_eq, QuotientGroup.ker_mk']
  rw [hcls]
  obtain ⟨U, hu, hg, hd, he⟩ := with_central_complement h W (hl i).2.1
  exact ⟨W, U, ⟨(MonoidHom.ofInjective (hl i).1).symm⟩, hu, hg, hd, he⟩

end HeinekenWitness.Remak
