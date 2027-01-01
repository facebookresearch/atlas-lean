/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterBlocks
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SecondCenter

/-!
# Central extensions assembled from embedded copies of the concrete group
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

private theorem concrete_stem : upperCentralSeries P 2 ≤ R P := by
  intro x hx
  obtain ⟨hb, _, ht⟩ := second_coords hx
  change x ∈ _root_.commutator P
  rw [← ab_kernel]
  change Multiplicative.ofAdd (x.b, red x.t) = (1 : Multiplicative (F × F))
  rw [hb, ht]; rfl

/-- In a copy of `P`, the second center belongs to the derived subgroup. -/
theorem copy_stem {W : Subgroup G} (e : W ≃* P) : upperCentralSeries W 2 ≤ R W := by
  rw [← Subgroup.comap_upperCentralSeries e]
  refine (comap_mono concrete_stem).trans ?_
  change (_root_.commutator P).comap e.toMonoidHom ≤ _root_.commutator W
  rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]
  exact (comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective _).le

/-- A genuine embedded copy of `P`, extended by a central subgroup containing its center, has
the local center and lifting properties used in the join argument. -/
theorem copy_block {C W : Subgroup G} (w : Nonempty (W ≃* P)) (hWC : Commuting W C)
    (hCC : Commuting C C) (hz : innerCenter W ≤ C) : CenterBlock C (W ⊔ C) := by
  have hcW : C ≤ centralizer W := fun x hx => mem_centralizer_iff.mpr fun y hy => (hWC y hy x hx).eq
  have hcS : C ≤ centralizer (W ⊔ C : Subgroup G) := by
    rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm,
      commutator_eq_bot_iff_le_centralizer]
    exact sup_le (commutator_eq_bot_iff_le_centralizer.mp (commuting_iff.mp hWC))
      (commutator_eq_bot_iff_le_centralizer.mp (commuting_iff.mp hCC))
  constructor
  · refine le_antisymm ?_ (le_inf le_sup_right hcS)
    rintro x ⟨hx, hcent⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hWC hx
    refine C.mul_mem (hz ⟨ha, mem_centralizer_iff.mpr (fun y hy => ?_)⟩) hb
    have h : Commute (a * b) y :=
      (mem_centralizer_iff.mp hcent y ((show W ≤ W ⊔ C from le_sup_left) hy)).symm
    simpa only [mul_inv_cancel_right] using (h.mul_left ((hWC y hy b hb).symm.inv_left)).symm.eq
  · intro x hx hn
    obtain ⟨a, ha, b, hb, rfl⟩ := decompose_join hWC hx
    have h₂ : (⟨a, ha⟩ : W) ∈ upperCentralSeries W 2 := by
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y; rw [upperCentralSeries_one]; apply mem_center_iff.mpr
      have hv := hn y.val ((show W ≤ W ⊔ C from le_sup_left) y.property)
      rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_commute.mpr (hWC _ y.property _ hb).symm] at hv
      simp only [mul_one, mul_inv_cancel, one_mul] at hv
      exact fun v => Subtype.ext (mem_centralizer_iff.mp (hcW hv) v.val v.property)
    have hm := mem_map_of_mem W.subtype (copy_stem w.some h₂)
    change a ∈ (_root_.commutator W).map W.subtype at hm
    rw [map_subtype_commutator] at hm
    have hle : ⁅W, W⁆ ≤ ⁅W ⊔ C, W ⊔ C⁆ := commutator_mono le_sup_left le_sup_left
    exact (⁅W ⊔ C, W ⊔ C⁆ ⊔ C : Subgroup G).mul_mem
      ((hle.trans (show ⁅W ⊔ C, W ⊔ C⁆ ≤ ⁅W ⊔ C, W ⊔ C⁆ ⊔ C from le_sup_left)) hm)
      ((show C ≤ ⁅W ⊔ C, W ⊔ C⁆ ⊔ C from le_sup_right) hb)

/-- Finite successive blocks, without assuming the desired center equality for their product. -/
inductive LiftBlocks (C : Subgroup G) : Subgroup G → Prop where
  /-- Start the construction with the abelian central subgroup alone. -/
  | start (h : Commuting C C) : LiftBlocks C C
  /-- Adjoin a copy of `P` whose center is in `C` and which commutes with earlier blocks modulo
  `C`. -/
  | add {S W : Subgroup G} : LiftBlocks C S → Nonempty (W ≃* P) →
      Commuting W C → innerCenter W ≤ C → ⁅W ⊔ C, S⁆ ≤ C → LiftBlocks C ((W ⊔ C) ⊔ S)

/-- The center of a group assembled from the lifted blocks is exactly their given common central
subgroup. -/
theorem center_from_lifts {C S : Subgroup G} [C.Normal] (h : LiftBlocks C S) :
    innerCenter S = C := by
  suffices t : Commuting C C ∧ CenterBlock C S from t.2.center_eq
  induction h with
  | start h => exact ⟨h, ⟨inf_eq_left.mpr (commutator_eq_bot_iff_le_centralizer.mp
      (commuting_iff.mp h)),
      fun x hx _ => (show C ≤ ⁅C, C⁆ ⊔ C from le_sup_right) hx⟩⟩
  | add _ hw hWC hz hcom ih => exact ⟨ih.1, block_join (copy_block hw hWC ih.1 hz) ih.2 hcom⟩

end HeinekenWitness.Key
