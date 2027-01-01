/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Int.Basic

/-!
# The coefficient group for a first-order interpretation

In a non-abelian variety we can work with two generators. A suitable power of the first has
prime or infinite order modulo the center. Consequently two noncentral powers always have a
noncentral common power, even when the coefficient group itself has no elements of prime order.
-/

@[expose] public section

namespace Cslib.GroupInterpretation

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

variable {B : Type} [Group B] {W : Set (FreeGroup ℕ)}

/-- A coefficient for the eventual values and two elements detecting centrality. -/
structure Coeff (B : Type) [Group B] where
  a : B
  b : B
  c : B
  detect : ∀ x, Commute b x → Commute c x → x ∈ Subgroup.center B
  active : a ∉ Subgroup.center B
  common : ∀ k l : ℤ, a ^ k ∉ Subgroup.center B → a ^ l ∉ Subgroup.center B →
    a ^ (k * l) ∉ Subgroup.center B

private theorem choosePower (x : B) (hx : x ∉ Subgroup.center B) :
    ∃ a : B, a ∉ Subgroup.center B ∧ ∀ k l : ℤ, a ^ k ∉ Subgroup.center B →
      a ^ l ∉ Subgroup.center B → a ^ (k * l) ∉ Subgroup.center B := by
  let q := QuotientGroup.mk' (Subgroup.center B)
  have ker (y : B) : q y = 1 ↔ y ∈ Subgroup.center B := QuotientGroup.eq_one_iff y
  have h1 : orderOf (q x) ≠ 1 := fun h ↦ hx ((ker x).mp (orderOf_eq_one_iff.mp h))
  obtain ⟨a, ha⟩ : ∃ a : B, orderOf (q a) = 0 ∨ (orderOf (q a)).Prime := by
    by_cases h : orderOf (q x) = 0
    · exact ⟨x, Or.inl h⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    exact ⟨x ^ (orderOf (q x) / p), Or.inr (by
      rw [map_pow, orderOf_pow_orderOf_div h hd]; exact hp)⟩
  have test (k : ℤ) : a ^ k ∈ Subgroup.center B ↔ (orderOf (q a) : ℤ) ∣ k := by
    rw [← ker, map_zpow, orderOf_dvd_iff_zpow_eq_one]
  refine ⟨a, fun hc ↦ ?_, ?_⟩
  · have h := orderOf_eq_one_iff.mpr ((ker a).mpr hc)
    exact ha.elim (fun h0 ↦ Nat.zero_ne_one (h0.symm.trans h)) (fun hp ↦ hp.ne_one h)
  · simp only [test]
    rcases ha with h | h
    · simp only [h, Nat.cast_zero, zero_dvd_iff]
      exact fun _ _ hk hl ↦ mul_ne_zero hk hl
    · have hp : Prime (orderOf (q a) : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
      exact fun _ _ hk hl hd ↦ (hp.dvd_or_dvd hd).elim hk hl

/-- Restrict a non-abelian model of the laws to a two-generator coefficient group. -/
theorem exists_coeff (h : SatisfiesLaws W B) {u v : B} (hne : u * v ≠ v * u) :
    ∃ (G : Type) (_ : Group G), SatisfiesLaws W G ∧ Nonempty (Coeff G) := by
  let H := Subgroup.closure ({u, v} : Set B)
  let b : H := ⟨u, Subgroup.subset_closure (by simp)⟩
  let c : H := ⟨v, Subgroup.subset_closure (by simp)⟩
  have hb : b ∉ Subgroup.center H := fun hc ↦
    hne (congrArg Subtype.val (Subgroup.mem_center_iff.mp hc c).symm)
  obtain ⟨a, ha, hm⟩ := choosePower b hb
  refine ⟨H, inferInstance, fun w hw f ↦ Subtype.ext (h w hw (H.subtype.comp f)),
    ⟨⟨a, b, c, ?_, ha, hm⟩⟩⟩
  intro x h₁ h₂
  refine Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_
  obtain ⟨y, hy⟩ := y
  change Commute y x.val
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact h₁.map H.subtype
    · rw [Set.mem_singleton_iff.mp hz]
      exact h₂.map H.subtype
  | one => exact Commute.one_left _
  | mul _ _ _ _ h₃ h₄ => exact h₃.mul_left h₄
  | inv _ _ h₃ => exact h₃.inv_left

/-- An equation holding in the coefficient group holds in every subgroup of every power. -/
theorem laws_power (h : SatisfiesLaws W B) {I : Type} (H : Subgroup (I → B)) :
    SatisfiesLaws W H := by
  intro w hw f
  exact Subtype.ext (funext fun i ↦ h w hw ((Pi.evalMonoidHom (fun _ : I ↦ B) i).comp
    (H.subtype.comp f)))

end Cslib.GroupInterpretation
