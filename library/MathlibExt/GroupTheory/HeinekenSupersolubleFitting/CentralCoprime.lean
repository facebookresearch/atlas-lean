/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.BlockFive
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CenterTransfer

/-!
# Coprime operators acting centrally on a stem group act trivially
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- A five-subgroup acting centrally on an eleven-subgroup acts trivially if the center of the
latter lies in its derived subgroup. -/
theorem central_coprime {D K : Subgroup G} (hD : IsPGroup 11 D) (hK : IsPGroup 5 K)
    (hz : innerCenter D ≤ ⁅D, D⁆) (hc : ⁅K, D⁆ ≤ innerCenter D) : ⁅K, D⁆ = ⊥ := by
  have hrot : ⁅⁅K, D⁆, D⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (hc.trans inf_le_right)
  have h₃ : ⁅⁅D, D⁆, K⁆ = ⊥ := commutator_commutator_eq_bot_of_rotate
    (by rwa [commutator_comm D K]) hrot
  have hkz : ⁅K, innerCenter D⁆ = ⊥ := (commutator_comm _ _).trans (eq_bot_iff.mpr
    ((commutator_mono hz le_rfl).trans h₃.le))
  apply eq_bot_iff.mpr
  apply commutator_le.mpr
  intro x hx y hy
  have hxy := hc (commutator_mem_commutator hx hy)
  have hcom := (commuting_iff.mpr hkz) x hx _ hxy
  obtain ⟨i, hi⟩ := hK ⟨x, hx⟩
  obtain ⟨j, hj⟩ := hD ⟨⁅x, y⁆, hxy.1⟩
  apply orderOf_eq_one_iff.mp
  have hp : ⁅x, y⁆ ^ (5 ^ i) = 1 := by
    rw [hcom.commutatorElement_pow_left, show x ^ (5 ^ i) = 1 from congrArg (fun t :
      K => t.val) hi]; simp
  exact Nat.eq_one_of_dvd_coprimes (((by decide : Nat.Coprime 5 11).pow_left i).pow_right j)
    (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one (congrArg (fun t : D => t.val) hj))

end HeinekenWitness.Key
