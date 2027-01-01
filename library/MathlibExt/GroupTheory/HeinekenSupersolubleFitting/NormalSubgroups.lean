/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectSplit
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ClosureBridge

/-!
# Closure of the key section under eleven-perfect normal subgroups
-/

@[expose] public section

namespace HeinekenWitness.Select

open Key
open Subgroup hiding commutator
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

private theorem intersect_join {D Y V Z : Subgroup G} [Y.Normal] (hz : Z ≤ D) (hzY : Z ≤ Y)
    (hD : D ≤ V ⊔ Z) (hc : Commuting V Z) : V ⊓ D ⊔ V ⊓ Y = V ⊓ (D ⊔ Y) := by
  let E := V ⊓ D
  have hgen : D ⊔ Y = E ⊔ Y := by rw [← slice_sup hz hD hc, sup_assoc, sup_eq_right.mpr hzY]
  refine le_antisymm (sup_le (inf_le_inf_left V le_sup_left) (inf_le_inf_left V le_sup_right)) ?_
  rintro x ⟨hx, hxy⟩
  rw [hgen] at hxy
  have hxy' : x ∈ (↑E : Set G) * ↑Y := by rwa [← mul_normal E Y]
  obtain ⟨a, ha, y, hy, rfl⟩ := hxy'
  have hyv := (V.mul_mem_cancel_left ha.1).mp hx
  exact (E ⊔ V ⊓ Y).mul_mem ((show E ≤ _ from le_sup_left) ha)
    ((show V ⊓ Y ≤ E ⊔ V ⊓ Y from le_sup_right) ⟨hyv, hy⟩)

private theorem realize {N : Subgroup G} [N.Normal] (Q : Sylow 5 N) (h :
    Member G) (hp : PerfectAt 11 N)
    (hJ : zder N = der N ⊓ J G) {Y C : Subgroup G} (s :
      Sequence (der N) (Q.toSubgroup.map N.subtype) Y C) :
    ∃ Y' C' : Subgroup N, Factors N Y' C' ∧ Y'.map N.subtype = der N ⊓ Y ∧
      C'.map N.subtype = cen N ⊔ C := by
  change (J N).map N.subtype = der N ⊓ J G at hJ
  let V := der N
  let Q₀ := Q.toSubgroup.map N.subtype
  have fin := h.finite
  have vN : V ≤ N := map_subtype_le _
  have vR := (der_inter h N hp).le.trans inf_le_left
  have vC : Commuting V (J G) := fun x hx _ hz => mem_centralizer_iff.mp hz.2 x (vR hx)
  have hcn : cen N ≤ centralizer Q₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_centralizer_iff.mpr fun y hy => congrArg Subtype.val (mem_center_iff.mp hx ⟨y,
      map_subtype_le _ hy⟩)
  induction s with
  | start => exact ⟨_, _, Factors.start, hJ, (sup_bot_eq _).symm⟩
  | @push Y C D U s dn jD dR dV e hu cz _ hint hc hdis hf ih =>
    obtain ⟨Y', C', sf, sy, sc⟩ := ih
    let E := V ⊓ D
    let E' := E.subgroupOf N
    have eN : E ≤ N := inf_le_left.trans vN
    have hE : E'.map N.subtype = E := map_subgroupOf_eq_of_le eN
    have gen : E ⊔ J G = D := slice_sup jD dV vC
    have commD : ⁅E, E⁆ = ⁅D, D⁆ := slice_commutator jD dV (fun x hx _ hz =>
      mem_centralizer_iff.mp hz.2 x (dR hx)) vC
    have dV' : ⁅D, D⁆ ≤ V := commD.ge.trans ((commutator_le_self E).trans inf_le_left)
    have ell : (lineOf E').map N.subtype = lineOf D := by
      rw [lineOf, Subgroup.map_inf _ _ _ N.subtype_injective, Subgroup.map_commutator, hE, commD,
        show (J N).map N.subtype = V ⊓ J G from hJ, ← inf_assoc, inf_eq_left.mpr dV']
    obtain ⟨W, Z, hw, hz, hs, hd⟩ := restrict_split vR jD dV e.some hu cz
    have wN : W ≤ N := (show W ≤ W ⊔ Z from le_sup_left).trans (hs.le.trans eN)
    have zN : Z ≤ N := (hz.trans inf_le_left).trans vN
    let W' := W.subgroupOf N
    let Z' := Z.subgroupOf N
    have hW' : W'.map N.subtype = W := map_subgroupOf_eq_of_le wN
    have hZ' : Z'.map N.subtype = Z := map_subgroupOf_eq_of_le zN
    have liftle {K L : Subgroup N} (h : K.map N.subtype ≤ L.map N.subtype) :=
      (map_le_map_iff_of_injective N.subtype_injective).mp h
    have liftEq := map_injective N.subtype_injective
    obtain ⟨yn, jY, cn⟩ := seq_basic s
    have hi : E' ⊓ Y' = J N := by
      apply liftEq
      rw [Subgroup.map_inf _ _ _ N.subtype_injective, hE, sy, hJ]
      change (V ⊓ D) ⊓ (V ⊓ Y) = V ⊓ J G
      rw [← hint, inf_assoc, inf_left_comm D V, inf_left_idem]
    have hcom : ⁅E', Y'⁆ ≤ J N := liftle (by
      rw [Subgroup.map_commutator, hE, sy, hJ]
      exact le_inf (commutator_le_of_le inf_le_left inf_le_left)
        ((commutator_mono inf_le_right inf_le_right).trans hc))
    have hC : C ≤ N := by
      exact (show C ≤ cen N ⊔ C from le_sup_right).trans (sc.ge.trans (map_subtype_le _))
    have hcz : Commuting C (cen N) := by
      rintro x hx _ ⟨z, hz, rfl⟩; exact congrArg Subtype.val (mem_center_iff.mp hz ⟨x, hC hx⟩)
    have hd' : Disjoint (lineOf E') C' := by
      rw [disjoint_iff]; apply liftEq
      rw [Subgroup.map_inf _ _ _ N.subtype_injective, ell, sc, Subgroup.map_bot]
      exact (separate_fixed hdis hf hcn hcz rfl).eq_bot
    have sf' := Factors.append (D := E') (W := W') (U := Z') sf (by infer_instance)
      (liftle (by rw [hJ, hE]; exact inf_le_inf_left V jD))
      (liftle (by rw [hE]; exact inf_le_left)) ⟨(subgroupOfEquivOfLe wN).trans hw.some⟩
      (liftle (by rw [hZ', hJ]; exact hz))
      (liftEq (by rw [Subgroup.map_sup, hE, hW', hZ', hs]))
      (disjoint_iff.mpr (liftEq (by rw [Subgroup.map_inf _ _ _ N.subtype_injective,
        hW', hZ', hd.eq_bot, Subgroup.map_bot])))
      hi hcom hd'
    refine ⟨_, _, sf', ?_, ?_⟩
    · rw [Subgroup.map_sup, hE, sy, intersect_join jD jY dV vC]
    · rw [Subgroup.map_sup, ell, sc]; ac_rfl

/-- K1 for the actual Heineken key groups. -/
theorem key_one : KeyOne := by
  intro G ginst h N hn hp
  let Q : Sylow 5 N := default
  obtain ⟨M, F, s, hM, hf, hc⟩ := select_factors h N hp Q
  obtain ⟨hJ, hZ⟩ := center_selection h N hp Q s hM hf hc
  obtain ⟨Y, C, hs, hy, hh⟩ := realize Q h hp hJ s
  apply (normal_subgroup_criterion h hp).mpr
  have hy' : Y = Key.R N := map_injective N.subtype_injective (hy.trans inf_sup_self)
  have hh' : C = J N := map_injective N.subtype_injective (hh.trans hZ)
  exact hy' ▸ hh' ▸ hs

end HeinekenWitness.Select
