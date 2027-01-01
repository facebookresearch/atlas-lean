/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.LocalDichotomy

/-!
# Isolated fixed cosets

For an automorphism of fourth power one on a 2-group and an invariant subgroup of
finite index, the induced permutation on left cosets has order dividing four. A fixed
coset cannot be unique if the index is even. This argument does not require normality.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Subgroup MulAction

variable {A : Type} [Group A] {s : MulAut A} {B : Subgroup A}

/-- An invariant subgroup giving the only fixed left coset. -/
structure Isolated (s : MulAut A) (B : Subgroup A) : Prop where
  /-- Membership is invariant. -/
  invariant : ∀ x, s x ∈ B ↔ x ∈ B
  /-- A representative of a fixed coset is already in the subgroup. -/
  reflect : ∀ x, x⁻¹ * s x ∈ B → x ∈ B

private lemma other_fixed {X : Type} [Finite X] (e : Equiv.Perm X)
    (he : ∀ x, e (e (e (e x))) = x) (hd : 2 ∣ Nat.card X) {a : X} (ha : e a = a) :
    ∃ b, e b = b ∧ a ≠ b := by
  have hp : IsPGroup 2 (zpowers e) := by
    apply IsPGroup.of_card_dvd_pow (n := 2)
    rw [Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
    ext x
    change (e ^ 4) x = x
    simpa [pow_succ] using he x
  have hl : zpowers e ≤ stabilizer (Equiv.Perm X) a := zpowers_le.mpr ha
  have hf : a ∈ fixedPoints (zpowers e) X := mem_fixedPoints.mpr fun g => hl g.property
  obtain ⟨b, hb, hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point X hd hf
  exact ⟨b, mem_fixedPoints.mp hb ⟨e, mem_zpowers e⟩, hn⟩

/-- An isolated subgroup of finite index in a 2-group is the whole group for an automorphism of
fourth power one, by `IsPGroup.index` and
`IsPGroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point`. -/
theorem Isolated.top (h : Isolated s B) (hs : Fourth s) (hp : IsPGroup 2 A)
    [B.FiniteIndex] : B = ⊤ := by
  obtain ⟨n, hn⟩ := hp.index B
  cases n with
  | zero => exact index_eq_one.mp (by simpa using hn)
  | succ n =>
    let e : Equiv.Perm (A ⧸ B) := Quotient.congr s.toEquiv (by
      intro x y
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change _ ↔ (s x)⁻¹ * s y ∈ B
      rw [← map_inv, ← map_mul, h.invariant])
    have he (q : A ⧸ B) : e (e (e (e q))) = q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg QuotientGroup.mk (hs x)
    have hd : 2 ∣ Nat.card (A ⧸ B) := by
      rw [← B.index_eq_card, hn, pow_succ']
      exact dvd_mul_right _ _
    have ha : e (QuotientGroup.mk 1) = QuotientGroup.mk 1 :=
      congrArg QuotientGroup.mk (map_one s)
    obtain ⟨q, hq, hne⟩ := other_fixed e he hd ha
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hm := h.reflect x (QuotientGroup.eq.mp hq.symm)
    exact (hne (QuotientGroup.eq.mpr (by simpa using hm))).elim

end MathlibExt.GroupTheory.BinaryBranchShift
