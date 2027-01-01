/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftModel

/-!
# Uniqueness of the five-core and eleven-residual in the lift
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

/-- Every homomorphism from an eleven-perfect group to an eleven-group is trivial. -/
theorem trivial_image {G L : Type*} [Group G] [Group L] (hp : PerfectAt 11 G)
    (hq : IsPGroup 11 L) (f : G →* L) : f = 1 := by
  apply MonoidHom.ker_eq_top_iff.mp
  apply hp f.ker
  exact ((hq.of_injective f.range.subtype f.range.subtype_injective).of_equiv
    (QuotientGroup.quotientKerEquivRange f).symm)

/-- A key subgroup of `U` lies in every normal subgroup `K` of `U` for which `U ⧸ K` is an
eleven-group. -/
theorem residual_le {U : Type*} [Group U] {D : Subgroup U} (hm : Member D)
    (K : Subgroup U) [K.Normal] (hp : IsPGroup 11 (U ⧸ K)) : D ≤ K := by
  intro x hx
  exact (QuotientGroup.eq_one_iff x).mp (DFunLike.congr_fun
    (trivial_image hm.perfect hp ((QuotientGroup.mk' K).comp D.subtype)) ⟨x, hx⟩)

/-- The kernel under the key section contains every normal five-subgroup, hence really is
`O_5(G)` when it is itself a normal five-subgroup. -/
theorem core_contains {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (D : Subgroup (G ⧸ C)) [D.Normal] (hq : IsPGroup 11 ((G ⧸ C) ⧸ D)) (hm : Member D)
    (A : Subgroup G) [ha : A.Normal] (hp : IsPGroup 5 A) : A ≤ C := by
  let f := QuotientGroup.mk' C
  let M := A.map f
  have hM : M.Normal := ha.map f (QuotientGroup.mk'_surjective _)
  have h₅ : IsPGroup 5 M := hp.map f
  have hMD : M ≤ D := by
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    let v := QuotientGroup.mk' D x
    obtain ⟨i, hi⟩ := h₅ ⟨x, hx⟩
    obtain ⟨j, hj⟩ := hq v
    have hpow : v ^ (5 ^ i) = 1 := by
      change (QuotientGroup.mk' D x) ^ _ = 1
      rw [← map_pow, show x ^ (5 ^ i) = 1 from congrArg Subtype.val hi, map_one]
    exact orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes
      (((by decide : Nat.Coprime 5 11).pow_left i).pow_right j)
      (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hj)
  have hbot := hm.noFive (M.subgroupOf D) (hM.subgroupOf D) (h₅.comap_subtype (K := D))
  have he : M = ⊥ := by
    rw [← map_subgroupOf_eq_of_le hMD, hbot, Subgroup.map_bot]
  exact (QuotientGroup.ker_mk' C) ▸ ((Subgroup.map_eq_bot_iff A).mp he)

end HeinekenWitness.Key
