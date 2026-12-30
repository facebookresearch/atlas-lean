/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CycleNonzero
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SelectNormal

/-!
# The weighted-word identity in an ambient normal subgroup
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key Select
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- For two key subgroups, the elements of the first derived group lying in the second subgroup
belong to the second derived group. -/
theorem der_inter_other {A B : Subgroup G} (ha : Member A) (hb : Member B) : der A ⊓ B ≤ der B := by
  rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
  let v : B := ⟨x.val, hy⟩
  let q := QuotientGroup.mk' (Key.R B)
  obtain ⟨n, hn⟩ := ha.derived ⟨x, hx⟩
  have h₁ : q v ^ (11 ^ n) = 1 := by
    rw [← map_pow, show v ^ (11 ^ n) = 1 from Subtype.ext (congrArg (fun t :
      Key.R A => t.val.val) hn), map_one]
  have h₂ : q v ^ 5 = 1 := (map_pow q v 5).symm.trans ((QuotientGroup.eq_one_iff _).mpr
    (hb.fifth _))
  exact ⟨v, (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((by decide : Nat.Coprime 5 11).pow_right n) (orderOf_dvd_of_pow_eq_one h₂)
      (orderOf_dvd_of_pow_eq_one h₁))), rfl⟩

/-- The fourfold commutator beginning with two weighted words for an operator of order dividing
five in a key subgroup vanishes when all inputs belong to its derived group. -/
theorem external_vanish {B : Subgroup G} (h : Member B) (g : B) (h₅ : g ^ 5 = 1) {x y v w : G}
    (hx : x ∈ der B) (hy : y ∈ der B) (hv : v ∈ der B) (hw : w ∈ der B) :
    ⁅⁅⁅word (MulAut.conj g.val) x, word (MulAut.conj g.val) y⁆, v⁆, w⁆ = 1 := by
  obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy; obtain ⟨v, hv, rfl⟩ :=
    hv; obtain ⟨w, hw, rfl⟩ := hw
  have ht := congrArg B.subtype (key_word_vanish h g h₅ hx hy hv hw)
  simpa only [map_one, map_commutatorElement, map_word B.subtype (MulAut.conj g)
    (MulAut.conj g.val) (fun _ => rfl)] using ht

/-- All differences `g x g⁻¹ x⁻¹` with `x ∈ A'` belong to `B'` even if `x` is not in `B`. -/
theorem seed_mem {A B : Subgroup G} [A.Normal] [B.Normal] (ha : Member A) (hb : Member B) (g : B)
    {x : A} (hx : x ∈ Key.R A) : (shiftSeed (Remak.quoConj A g.val) x).val ∈ der B := by
  change ⁅g.val, x.val⁆ ∈ der B
  have hh := commutator_mem_commutator g.property (show x.val ∈ der A from ⟨x, hx, rfl⟩)
  exact der_inter_other ha hb ⟨commutator_le_right _ _ hh, commutator_le_left _ _ hh⟩

end HeinekenWitness.Orbit
