/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.KeySection

/-!
# The elements of prime exponent in the center of a normal prime-power subgroup
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator

variable {G : Type*} [Group G]

/-- The central elements of a subgroup whose orders divide `p`, considered in the ambient group.
-/
def primeCenter (p : ℕ) (S : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ innerCenter S ∧ x ^ p = 1}
  one_mem' := ⟨(innerCenter S).one_mem, one_pow _⟩
  mul_mem' {x y} hx hy := ⟨(innerCenter S).mul_mem hx.1 hy.1, by
    have hxy : Commute x y := mem_centralizer_iff.mp hy.1.2 _ hx.1.1
    rw [hxy.mul_pow, hx.2, hy.2, one_mul]⟩
  inv_mem' hx := ⟨(innerCenter S).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

/-- The elements of central prime exponent in a normal subgroup form a normal subgroup of the
ambient group. -/
instance normalPrimeCenter (p : ℕ) (S : Subgroup G) [S.Normal] : (primeCenter p S).Normal := by
  have hz : (innerCenter S).Normal := by unfold innerCenter; infer_instance
  refine ⟨fun x hx g => ⟨hz.conj_mem _ hx.1 g, ?_⟩⟩
  change ((MulAut.conj g) x) ^ p = 1
  rw [← map_pow, hx.2, map_one]

/-- A nontrivial finite `p`-group has a nontrivial central subgroup of elements of order dividing
`p`. -/
theorem primeCenter_ne_bot {p : ℕ} [Fact p.Prime] [Finite G] (S : Subgroup G) [Nontrivial S]
    (hS : IsPGroup p S) : primeCenter p S ≠ ⊥ := by
  have hn : Nontrivial (center S) := (nontrivial_iff_ne_bot _).mpr hS.bot_lt_center.ne'
  have hp := hS.of_injective (center S).subtype (center S).subtype_injective
  have hd : p ∣ Nat.card (center S) := hp.card_eq_or_dvd.resolve_left
    (Finite.one_lt_card_iff_nontrivial.mpr hn).ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
  have ht : (z.val.val : G) ∈ primeCenter p S := by
    refine ⟨⟨z.val.property, mem_centralizer_iff.mpr (fun x hx => ?_)⟩, ?_⟩
    · exact congrArg Subtype.val (mem_center_iff.mp z.property ⟨x, hx⟩)
    · exact congrArg (fun a : center S => a.val.val) (hz ▸ pow_orderOf_eq_one z)
  intro hbot
  rw [hbot, mem_bot] at ht
  have he : z = 1 := Subtype.ext (Subtype.ext ht)
  rw [he, orderOf_one] at hz
  exact (Fact.out : Nat.Prime p).ne_one hz.symm

end HeinekenWitness.Key
