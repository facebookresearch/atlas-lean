/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectLine
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectNormal

/-!
# Active and inactive central lines in a restricted decomposition
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

/-- The derived center is normal in the ambient group. -/
instance normalJG : (J G).Normal := by unfold J innerCenter; infer_instance

/-- The only subgroups of a subgroup of order eleven are the trivial subgroup and the whole
subgroup. -/
theorem eq_line_or_bot [Finite G] {M Z : Subgroup G} (hle : M ≤ Z) (hc : Nat.card Z = 11) :
    M = ⊥ ∨ M = Z := by
  have hd := card_dvd_of_le hle; rw [hc, Nat.dvd_prime (by decide : Nat.Prime 11)] at hd
  exact hd.imp M.eq_bot_iff_card.mpr (fun h => eq_of_le_of_card_ge hle (h.trans hc.symm).ge)

/-- For a block centralized modulo the derived center by `Q`, its eleventh-power line is
centralized by `Q`. -/
theorem inactive_fixed {D Q : Subgroup G} (hd : D ≤ Key.R G) (p : D →* G) (hr : p.range = lineOf D)
    (he : ∀ d : D, p d = d.val ^ 11) (h : Member G) (ht : ⁅D, Q⁆ ≤ J G) :
      lineOf D ≤ centralizer Q := by
  rw [← hr]; rintro _ ⟨d, rfl⟩
  apply mem_centralizer_iff.mpr
  intro q hq
  let v := ⁅q, d.val⁆
  have hv : v ∈ J G := ht ((commutator_comm Q D).le (commutator_mem_commutator hq d.property))
  have hc : Commute d.val v := mem_centralizer_iff.mp hv.2 _ (hd d.property)
  have ha : MulAut.conj q d.val = v * d.val := by simp [v, commutatorElement_def, mul_assoc]
  have hh := map_pow (MulAut.conj q) d.val 11
  rw [ha, hc.symm.mul_pow, (derived_center_elementary h).2 _ hv, one_mul] at hh
  rw [he]; exact mul_inv_eq_iff_eq_mul.mp hh

/-- A normal block generated modulo the elementary derived center by action commutators has no
nonidentity fixed point on its order-eleven power line. -/
theorem active_fixed_bot {D Q : Subgroup G} [D.Normal] (hJD : J G ≤ D) (h : Member G)
    (p : D →* G) (hr : p.range = lineOf D) (he : ∀ d : D, p d = d.val ^ 11)
    (hc : Nat.card (lineOf D) = 11) (gen : D ≤ ⁅D, Q⁆ ⊔ J G) : lineOf D ⊓ centralizer Q = ⊥ := by
  have fin := h.finite
  apply (eq_line_or_bot (inf_le_left (a := lineOf D) (b := centralizer (Q :
    Set G))) hc).resolve_right
  intro hall
  have hfix : lineOf D ≤ centralizer Q := hall.symm.trans_le inf_le_right
  let K := p.ker.map D.subtype
  have hz : J G ≤ K := fun z hZ => ⟨⟨z, hJD hZ⟩, (show p ⟨z, hJD hZ⟩ = 1 from
    (he _).trans ((derived_center_elementary h).2 _ hZ)), rfl⟩
  have hm : ⁅D, Q⁆ ≤ K := by
    rw [commutator_comm]; apply commutator_le.mpr
    intro q hq d hd
    let v : D := ⟨d, hd⟩
    let a := MulAut.conjNormal (H := D) q
    have hv : p v ∈ lineOf D := hr ▸ (show p v ∈ p.range from ⟨v, rfl⟩)
    have hcon : Commute q (p v) := mem_centralizer_iff.mp (hfix hv) q hq
    have hh : p (a v) = p v := by
      rw [he (a v)]; change (MulAut.conj q d) ^ 11 = _
      rw [← map_pow, ← show p v = d ^ 11 from he v]; exact hcon.mul_inv_cancel
    refine ⟨a v * v⁻¹, ?_, rfl⟩; change p (a v * v⁻¹) = 1
    rw [map_mul, map_inv, hh, mul_inv_cancel]
  have hK := gen.trans (sup_le hm hz)
  have htr : p.range = ⊥ := eq_bot_iff.mpr (by
    rintro _ ⟨d, rfl⟩
    obtain ⟨w, hw, hd⟩ := hK d.property
    exact (Subtype.ext hd : w = d) ▸ hw)
  rw [← hr, htr, card_bot] at hc; contradiction

/-- Dedekind's identity for a full preimage lying inside `V Z`, with `Z` central there. -/
theorem slice_sup {D V Z : Subgroup G} (hZD : Z ≤ D) (hv : D ≤ V ⊔ Z) (hc : Commuting V Z) :
    (V ⊓ D) ⊔ Z = D := by
  apply le_antisymm (sup_le inf_le_right hZD)
  intro d hd; obtain ⟨v, hV, z, hZ, eq⟩ := decompose_join hc (hv hd)
  have hD : v ∈ D := by rw [← mul_inv_cancel_right v z, eq]; exact D.mul_mem hd (D.inv_mem (hZD hZ))
  exact eq ▸ (((V ⊓ D) ⊔ Z).mul_mem ((show V ⊓ D ≤ _ from le_sup_left) ⟨hV, hD⟩)
    ((show Z ≤ (V ⊓ D) ⊔ Z from le_sup_right) hZ))

/-- If intersecting `D` with `V` loses only elements of a subgroup `Z` centralizing both, the
derived subgroup of the intersection is the derived subgroup of `D`. -/
theorem slice_commutator {D V Z : Subgroup G} [V.Normal] [D.Normal] (hZD : Z ≤ D)
    (hv : D ≤ V ⊔ Z) (hu : Commuting D Z) (hc : Commuting V Z) : ⁅V ⊓ D, V ⊓ D⁆ = ⁅D, D⁆ := by
  let E := V ⊓ D
  have hgen := slice_sup hZD hv hc
  have hDZ := commuting_iff.mp hu
  have hZE : ⁅Z, E⁆ = ⊥ := (commutator_comm Z E).trans (eq_bot_iff.mpr
    ((commutator_mono inf_le_right le_rfl).trans hDZ.le))
  have hh : ⁅D, D⁆ = ⁅E, E⁆ := calc
    _ = ⁅E ⊔ Z, D⁆ := congrArg (⁅·, D⁆) hgen.symm
    _ = ⁅E, D⁆ := by rw [commutator_sup_right, commutator_comm Z D, hDZ, sup_bot_eq]
    _ = ⁅E, E ⊔ Z⁆ := congrArg (⁅E, ·⁆) hgen.symm
    _ = _ := by rw [commutator_sup_left, commutator_comm E Z, hZE, sup_bot_eq]
  exact hh.symm

end HeinekenWitness.Select
