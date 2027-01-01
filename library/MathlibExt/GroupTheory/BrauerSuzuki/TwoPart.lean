/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.ChineseRemainder

/-!
# A common power extracting the 2-part

Take a power congruent to one modulo the Sylow order and zero modulo the index.
The same exponent works on subgroups and commutes with conjugation. This does not
require the power map itself to be a homomorphism.
-/

namespace BrauerSuzuki

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-- `e` is odd, takes every element of `G` to one of 2-power order by powering,
fixes elements of 2-power order, and kills precisely the elements of odd order. -/
public structure TwoExponent (G : Type*) [Group G] (e : ℕ) : Prop where
  odd : Odd e
  power : ∀ g : G, ∃ n : ℕ, (g ^ e) ^ 2 ^ n = 1
  fixes : ∀ g : G, (∃ n : ℕ, g ^ 2 ^ n = 1) → g ^ e = g
  trivial : ∀ g : G, g ^ e = 1 ↔ Odd (orderOf g)

/-- A common 2-part exponent for a group works on any group mapping injectively into it. -/
public theorem TwoExponent.pull {e : ℕ} (he : TwoExponent G e) (φ : H →* G)
    (hφ : Function.Injective φ) : TwoExponent H e := by
  refine ⟨he.odd, fun g => ?_, fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨n, hn⟩ := he.power (φ g)
    exact ⟨n, hφ (by simpa only [map_pow, map_one] using hn)⟩
  · obtain ⟨n, hn⟩ := hg
    apply hφ
    rw [map_pow]
    exact he.fixes _ ⟨n, by rw [← map_pow, hn, map_one]⟩
  · rw [← hφ.eq_iff, map_pow, map_one, he.trivial, orderOf_injective φ hφ]

/-- In a finite group a common exponent extracts the 2-parts of all elements. -/
public theorem exists_twoExponent (G : Type*) [Group G] [Finite G] :
    ∃ e, TwoExponent G e := by
  let P : Sylow 2 G := Classical.arbitrary _
  let S : Subgroup G := P
  have hi : Odd S.index := Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; exact P.not_dvd_index)
  obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
  change Nat.card S = 2 ^ k at hk
  obtain ⟨e, he, he'⟩ := Nat.chineseRemainder ((Nat.coprime_two_left.mpr hi).pow_left (k + 1)) 1 0
  have hodd : Odd e := by
    have h2 := he.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero k))
    rw [Nat.odd_iff]
    exact h2
  have hd := Nat.modEq_zero_iff_dvd.mp he'
  have hcard (g : G) : orderOf g ∣ Nat.card S * S.index := by
    rw [card_mul_index]; exact orderOf_dvd_natCard g
  refine ⟨e, hodd, fun g => ⟨k, ?_⟩, fun g hg => ?_, fun g => ?_⟩
  · rw [← pow_mul, mul_comm, ← hk, ← orderOf_dvd_iff_pow_eq_one]
    exact dvd_trans (hcard g) (Nat.mul_dvd_mul_left _ hd)
  · obtain ⟨n, hn⟩ := hg
    have hcop := ((Nat.coprime_two_left.mpr hi).pow_left n).coprime_dvd_left
      (orderOf_dvd_of_pow_eq_one hn)
    have hd' := hcop.dvd_of_dvd_mul_right (hcard g)
    rw [hk] at hd'
    exact (pow_eq_pow_iff_modEq.mpr (he.of_dvd (dvd_trans hd' (pow_dvd_pow _ k.le_succ)))).trans
      (pow_one g)
  · rw [← orderOf_dvd_iff_pow_eq_one]
    refine ⟨hodd.of_dvd_nat, fun ho => ?_⟩
    have hcop := (Nat.coprime_two_right.mpr ho).pow_right k
    rw [← hk] at hcop
    exact dvd_trans (hcop.dvd_of_dvd_mul_left (hcard g)) hd

/-- In a finite group, the image of a 2-group under a homomorphism can be conjugated into
any fixed Sylow 2-subgroup, by `IsPGroup.exists_le_sylow` and Sylow conjugacy. -/
public theorem conjugate_into [Finite G] (P : Sylow 2 G) (φ : H →* G) (h : IsPGroup 2 H) :
    ∃ a : G, ∀ x : H, a * φ x * a⁻¹ ∈ (P : Subgroup G) := by
  have hr : IsPGroup 2 φ.range := h.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨Q, hQ⟩ := hr.exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨a, fun x => ?_⟩
  rw [← ha, Sylow.coe_subgroup_smul]
  exact Subgroup.smul_mem_pointwise_smul (φ x) (MulAut.conj a) _ (hQ ⟨x, rfl⟩)

/-- In a finite group an element killed by a power of two is conjugate to a member of
any given Sylow 2-subgroup. -/
public theorem conjugate_element [Finite G] (P : Sylow 2 G) (x : G)
    (hx : ∃ n : ℕ, x ^ 2 ^ n = 1) : ∃ s : P, IsConj x (s : G) := by
  obtain ⟨n, hn⟩ := hx
  have hp : IsPGroup 2 (zpowers x) := .of_card_dvd_pow (n := n)
    (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hn)
  obtain ⟨a, ha⟩ := conjugate_into P (zpowers x).subtype hp
  exact ⟨⟨a * x * a⁻¹, ha ⟨x, mem_zpowers x⟩⟩, isConj_iff.mpr ⟨a, rfl⟩⟩

end BrauerSuzuki
