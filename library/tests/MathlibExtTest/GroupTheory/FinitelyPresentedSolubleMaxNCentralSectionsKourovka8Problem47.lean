/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyPresentedSolubleMaxNCentralSectionsKourovka8Problem47
import Mathlib.GroupTheory.Subgroup.Center

open MathlibExt.GroupTheory.FinitelyPresentedSolubleMaxNCentralSectionsKourovka8Problem47Wanted

-- Even the full centre of every quotient of the same witness is finitely generated.
example : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.IsSolvable G ∧
    ¬ WellFoundedGT {N : Subgroup G // N.Normal} ∧
    ∀ (K : Subgroup G) [K.Normal], Group.FG (Subgroup.center (G ⧸ K)) := by
  obtain ⟨G, hG, hfp, hsol, hchain, hall⟩ := finitelyPresentedSolubleCentralSectionsFG_holds
  refine ⟨G, hG, hfp, hsol, hchain, ?_⟩
  intro K hK
  let q := QuotientGroup.mk' K
  let H := (Subgroup.center (G ⧸ K)).comap q
  have hKH : K ≤ H := by
    intro a ha
    change q a ∈ Subgroup.center (G ⧸ K)
    rw [show q a = 1 from (QuotientGroup.eq_one_iff _).mpr ha]
    exact Subgroup.one_mem _
  have hfg : Group.FG (H ⧸ K.subgroupOf H) := by
    refine hall H K hKH ?_
    intro a ha b
    have hc := Subgroup.mem_center_iff.mp (show q a ∈ Subgroup.center (G ⧸ K) from ha) (q b)
    apply (QuotientGroup.eq_one_iff (N := K) _).mp
    change q (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hc, mul_inv_cancel_right, mul_inv_cancel]
  let f := (q.comp H.subtype).codRestrict (Subgroup.center (G ⧸ K)) fun a => a.2
  have hf : Function.Surjective f := by
    rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K b
    exact ⟨⟨a, hb⟩, rfl⟩
  have he : K.subgroupOf H = f.ker := by
    ext a
    change (a : G) ∈ K ↔ f a = 1
    rw [Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff (N := K) _).symm
  let e := (QuotientGroup.quotientMulEquivOfEq he).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
