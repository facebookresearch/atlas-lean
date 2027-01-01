/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.PlusMoved
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Elementary

/-!
# Recovering the center from lifted factors that commute modulo a central subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

/-- Commutation with every element of `S` has its value in `C`. -/
def Near (S C : Subgroup G) (g : G) := ∀ s ∈ S, ⁅g, s⁆ ∈ C

/-- A local condition on a full preimage: its center is `C`, and every central coset modulo
`C` has a representative in the derived subgroup. -/
structure CenterBlock (C S : Subgroup G) : Prop where
  /-- The center of this block in the ambient group is exactly the given subgroup. -/
  center_eq : innerCenter S = C
  /-- A central coset of the block modulo `C` has a representative in its derived subgroup. -/
  stem : ∀ x ∈ S, Near S C x → x ∈ ⁅S, S⁆ ⊔ C

/-- For factors commuting modulo `C`, centrality of a product modulo `C` separates into centrality
on each factor. -/
theorem near_sep {U V C : Subgroup G} [C.Normal] (hm : ⁅U, V⁆ ≤ C)
    {u v : G} (hu : u ∈ U) (hv : v ∈ V) (hc : Near (U ⊔ V) C (u * v)) :
      Near U C u ∧ Near V C v := by
  let q := QuotientGroup.mk' C
  have test (a b : G) : ⁅a, b⁆ ∈ C ↔ Commute (q a) (q b) := by
    rw [← commutatorElement_eq_one_iff_commute,
      ← map_commutatorElement]; exact (QuotientGroup.eq_one_iff _).symm
  have hxy (x : G) (hx : x ∈ U ⊔ V) : Commute (q u * q v) (q x) :=
    (map_mul q u v) ▸ (test _ _).1 (hc _ hx)
  constructor
  · intro x hx
    have h₀ := (test _ _).mp (hm (commutator_mem_commutator hx hv))
    apply (test _ _).mpr
    simpa only [mul_inv_cancel_right] using
      (hxy x ((show U ≤ U ⊔ V from le_sup_left) hx)).mul_left h₀.symm.inv_left
  · intro x hx
    have h₀ := (test _ _).mp (hm (commutator_mem_commutator hu hx))
    apply (test _ _).mpr
    simpa only [inv_mul_cancel_left] using
      h₀.inv_left.mul_left (hxy x ((show V ≤ U ⊔ V from le_sup_right) hx))

private theorem cross_central {U V C : Subgroup G} (hm : ⁅U, V⁆ ≤ C) (hU : C ≤ centralizer U)
    (hV : C ≤ centralizer V) : ⁅U, U⁆ ⊔ C ≤ centralizer V := by
  have hr : ⁅⁅U, V⁆, U⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (hm.trans hU)
  exact sup_le (commutator_eq_bot_iff_le_centralizer.mp (commutator_commutator_eq_bot_of_rotate hr
    (by rwa [commutator_comm V U]))) hV

/-- A family can be assembled one factor at a time. Centrality of the mixed commutators plus the
local conditions on each factor suffice; centrality of the mixed centers alone would not. -/
theorem block_join {C U V : Subgroup G} [C.Normal] (a : CenterBlock C U) (b : CenterBlock C V)
    (hm : ⁅U, V⁆ ≤ C) : CenterBlock C (U ⊔ V) := by
  have hCU : C ≤ U := a.center_eq ▸ (show innerCenter U ≤ U from inf_le_left)
  have hCV : C ≤ V := b.center_eq ▸ (show innerCenter V ≤ V from inf_le_left)
  have hcu : C ≤ centralizer U :=
    a.center_eq ▸ (show innerCenter U ≤ centralizer U from inf_le_right)
  have hcv : C ≤ centralizer V :=
    b.center_eq ▸ (show innerCenter V ≤ centralizer V from inf_le_right)
  have commuteC (W : Subgroup G) (h : C ≤ centralizer W) : W ≤ centralizer C :=
    commutator_eq_bot_iff_le_centralizer.mp ((commutator_comm W C).trans
      (commutator_eq_bot_iff_le_centralizer.mpr h))
  have hcJoin : C ≤ centralizer (U ⊔ V : Subgroup G) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
    exact sup_le (commuteC U hcu) (commuteC V hcv)
  have decomp {x : G} (hx : x ∈ U ⊔ V) : ∃ u ∈ U, ∃ v ∈ V, u * v = x := by
    change x ∈ (↑U : Set G) * ↑V
    rwa [← coe_mul_of_left_le_normalizer_right U V (le_normalizer_iff_commutator_le_right.mpr
      (hm.trans hCV))]
  have stages {u v : G} (hu : u ∈ U) (hv : v ∈ V) (hn : Near (U ⊔ V) C (u * v)) :
      u ∈ ⁅U, U⁆ ⊔ C ∧ v ∈ ⁅V, V⁆ ⊔ C := by
    obtain ⟨hu', hv'⟩ := near_sep hm hu hv hn
    exact ⟨a.stem u hu hu', b.stem v hv hv'⟩
  constructor
  · refine le_antisymm ?_ (le_inf (hCU.trans le_sup_left) hcJoin)
    rintro x ⟨hx, hz⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := decomp hx
    have hc (y : G) (hy : y ∈ U ⊔ V) : Commute (u * v) y := (mem_centralizer_iff.mp hz y hy).symm
    obtain ⟨u', v'⟩ := stages hu hv (fun y hy => (commutatorElement_eq_one_iff_commute.mpr
      (hc y hy)).symm ▸ C.one_mem)
    have hU := cross_central hm hcu hcv u'
    have hV := cross_central ((commutator_comm V U).trans_le hm) hcv hcu v'
    apply C.mul_mem
    · rw [← a.center_eq]
      refine ⟨hu, mem_centralizer_iff.mpr (fun y hy => ?_)⟩
      have h := hc y ((show U ≤ U ⊔ V from le_sup_left) hy)
      have h₀ : Commute v y := (mem_centralizer_iff.mp hV y hy).symm
      simpa only [mul_inv_cancel_right] using (h.mul_left (Commute.inv_left h₀)).symm.eq
    · rw [← b.center_eq]
      refine ⟨hv, mem_centralizer_iff.mpr (fun y hy => ?_)⟩
      have h := hc y ((show V ≤ U ⊔ V from le_sup_right) hy)
      have h₀ : Commute u y := (mem_centralizer_iff.mp hU y hy).symm
      simpa only [inv_mul_cancel_left] using ((Commute.inv_left h₀).mul_left h).symm.eq
  · intro x hx hn
    obtain ⟨u, hu, v, hv, rfl⟩ := decomp hx
    obtain ⟨u', v'⟩ := stages hu hv hn
    exact (⁅U ⊔ V, U ⊔ V⁆ ⊔ C : Subgroup G).mul_mem
      ((sup_le_sup_right (commutator_mono le_sup_left le_sup_left) C) u')
      ((sup_le_sup_right (commutator_mono le_sup_right le_sup_right) C) v')

end HeinekenWitness.Key
