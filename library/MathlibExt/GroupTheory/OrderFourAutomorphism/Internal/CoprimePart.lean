/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Automorphisms
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.FiniteFitting
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The part of an abelian normal subgroup of order coprime to a prime

Let `A` be an abelian normal subgroup of a finite group `G`, and `S` a normal subgroup that is a
`p`-group modulo `A`. The elements of `A` of order coprime to `p` form a normal subgroup
`coprimePart A p`, on which `S` acts by conjugation. The elements of `S` that act trivially lie in
the Fitting subgroup of `G` (`mem_fittingSubgroup_of_smul`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimePart

open Subgroup Automorphisms FiniteFitting
open MathlibExt.GroupTheory.NilpotentThreeConjugatesFittingKourovka17Problem40Wanted
  (fittingSubgroup)
open scoped IsMulCommutative

variable {G : Type*} [Group G]

/-- The action of a subgroup `S` by conjugation on an abelian normal subgroup, written additively.
-/
scoped instance conjAction (S V : Subgroup G) [V.Normal] [IsMulCommutative V] :
    DistribMulAction S (Additive V) where
  smul s v := Additive.ofMul (MulAut.conjNormal (s : G) v.toMul)
  one_smul v := by
    change Additive.ofMul (MulAut.conjNormal ((1 : S) : G) v.toMul) = v
    rw [OneMemClass.coe_one, map_one]
    rfl
  mul_smul s t v := by
    change Additive.ofMul (MulAut.conjNormal ((s * t : S) : G) v.toMul) = _
    rw [Subgroup.coe_mul, map_mul]
    rfl
  smul_zero s := by
    change Additive.ofMul (MulAut.conjNormal (s : G) 1) = 0
    rw [map_one]
    rfl
  smul_add s v w := by
    change Additive.ofMul (MulAut.conjNormal (s : G) (v.toMul * w.toMul)) = _
    rw [map_mul]
    rfl

/-- For `s` in the subgroup `S` and `v` in the abelian normal subgroup `V`, the vector `s • v` is
the conjugate `s v s⁻¹` in the group. -/
theorem coe_conjAction {S V : Subgroup G} [V.Normal] [IsMulCommutative V] (s : S)
    (v : Additive V) : ((s • v).toMul : G) = s * (v.toMul : G) * (s : G)⁻¹ :=
  MulAut.conjNormal_apply (s : G) v.toMul

variable (A : Subgroup G) [IsMulCommutative A] (p : ℕ)

/-- The subgroup of the elements of order coprime to `p` of an abelian subgroup `A`. -/
def coprimePart : Subgroup G where
  carrier := {a | a ∈ A ∧ (orderOf a).Coprime p}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    have hc : Commute a b := congrArg Subtype.val (mul_comm (⟨a, ha.1⟩ : A) ⟨b, hb.1⟩)
    exact Nat.Coprime.coprime_dvd_left hc.orderOf_mul_dvd_mul_orderOf (ha.2.mul_left hb.2)
  one_mem' := ⟨one_mem _, by rw [orderOf_one]; exact Nat.coprime_one_left p⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by rw [orderOf_inv]; exact ha.2⟩

/-- The coprime part of an abelian subgroup is abelian, by Mathlib's `isMulCommutative_anti`. -/
instance coprimePart_isMulCommutative : IsMulCommutative (coprimePart A p) :=
  isMulCommutative_anti (show coprimePart A p ≤ A from fun _ hx => hx.1)

/-- The coprime part of a normal abelian subgroup is normal. -/
instance coprimePart_normal [hA : A.Normal] : (coprimePart A p).Normal :=
  ⟨fun a ha g => ⟨hA.conj_mem a ha.1 g, by
    rw [show orderOf (g * a * g⁻¹) = orderOf a from (MulAut.conj g).orderOf_eq a]
    exact ha.2⟩⟩

variable {A p}

/-- An automorphism that preserves the abelian subgroup `A` preserves its coprime part. -/
private theorem map_mem_coprimePart {σ : MulAut G} (hAσ : ∀ x ∈ A, σ x ∈ A) :
    ∀ a ∈ coprimePart A p, σ a ∈ coprimePart A p := fun a ha => ⟨hAσ a ha.1, by
  rw [(σ : G ≃* G).orderOf_eq a]
  exact ha.2⟩

variable [Finite G]

variable (p) in
/-- For an automorphism `σ` of a finite group that preserves the abelian subgroup `A`, the
endomorphism of the coprime part of `A` given by `σ`, written additively. -/
noncomputable def coprimeMap (σ : MulAut G) (hAσ : ∀ x ∈ A, σ x ∈ A) :
    Additive (coprimePart A p) →+ Additive (coprimePart A p) :=
  MonoidHom.toAdditive
    (restrictAut σ (coprimePart A p) (by exact map_mem_coprimePart hAσ)).toMonoidHom

/-- Let `σ` be an automorphism of a finite group with `σ⁴ = 1` that preserves the abelian subgroup
`A`. Then the fourth power of `coprimeMap p σ` is the identity. -/
theorem coprimeMap_four {σ : MulAut G} (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) (hAσ : ∀ x ∈ A, σ x ∈ A)
    (v : Additive (coprimePart A p)) :
    coprimeMap p σ hAσ (coprimeMap p σ hAσ (coprimeMap p σ hAσ (coprimeMap p σ hAσ v))) = v :=
  congrArg Additive.ofMul (Subtype.ext (hσ4 _))

/-- Let `σ` be an automorphism of a finite group that preserves the abelian subgroup `A`. Then
`coprimeMap p σ` has at most as many fixed points as `σ`. -/
theorem card_fixed_coprimeMap_le (σ : MulAut G) (hAσ : ∀ x ∈ A, σ x ∈ A) :
    Nat.card {v : Additive (coprimePart A p) // coprimeMap p σ hAσ v = v} ≤
      Nat.card {x : G // σ x = x} :=
  card_fixed_restrict_le σ (coprimePart A p) (map_mem_coprimePart hAσ)

/-- For a prime `p` and finite `G`, the order of the coprime part of an abelian subgroup `A` is
coprime to `p`. -/
theorem card_coprimePart_coprime [hp : Fact p.Prime] :
    (Nat.card (Additive (coprimePart A p))).Coprime p := by
  refine (Nat.Prime.coprime_iff_not_dvd hp.out).mpr (fun hd => ?_) |>.symm
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := coprimePart A p) p hd
  have h1 : (orderOf (a : G)).Coprime p := a.2.2
  rw [orderOf_coe, ha, Nat.coprime_self] at h1
  exact hp.out.one_lt.ne' h1

variable [A.Normal]

/-- Let `σ` be an automorphism of a finite group that preserves the abelian normal subgroup `A` and
the subgroup `S`. For `s ∈ S` and `v` in the coprime part of `A`, `coprimeMap p σ` maps `s • v` to
`σ(s) • coprimeMap p σ v`. -/
theorem coprimeMap_smul {σ : MulAut G} (hAσ : ∀ x ∈ A, σ x ∈ A) {S : Subgroup G}
    (hSσ : ∀ x ∈ S, σ x ∈ S) (s : S) (v : Additive (coprimePart A p)) :
    coprimeMap p σ hAσ (s • v) = restrictAut σ S hSσ s • coprimeMap p σ hAσ v := by
  refine congrArg Additive.ofMul (Subtype.ext ?_ : (coprimeMap p σ hAσ (s • v)).toMul =
    (restrictAut σ S hSσ s • coprimeMap p σ hAσ v).toMul)
  rw [coe_conjAction]
  change σ ((s • v).toMul : G) = σ s * σ (v.toMul : G) * (σ s)⁻¹
  rw [coe_conjAction, map_mul, map_mul, map_inv]

omit [Finite G] in
/-- Let `A` be an abelian normal subgroup. The elements of a subgroup `S` that lie in `A` act
trivially on the coprime part of `A`. -/
theorem smul_eq_self {S : Subgroup G} {s : S} (hs : (s : G) ∈ A)
    (v : Additive (coprimePart A p)) : s • v = v := by
  refine congrArg Additive.ofMul (Subtype.ext ?_ : (s • v).toMul = v.toMul)
  rw [coe_conjAction, setLike_mul_comm hs v.toMul.2.1, mul_inv_cancel_right]

/-- **Trivial action on the coprime part.** Let `A` be an abelian normal subgroup and `S` a normal
subgroup of a finite group, and let `p` be a prime such that every element of `S` has some
`p ^ k`-th power in `A`. Then the elements of `S` that act trivially on the coprime part of `A` lie
in the Fitting subgroup. -/
theorem mem_fittingSubgroup_of_smul {S : Subgroup G} [S.Normal] [hp : Fact p.Prime]
    (hSp : ∀ x ∈ S, ∃ k : ℕ, x ^ p ^ k ∈ A) {s : S}
    (hs : ∀ v : Additive (coprimePart A p), s • v = v) : (s : G) ∈ fittingSubgroup G := by
  let W : Subgroup G := S ⊓ centralizer (coprimePart A p : Set G)
  have hWn : W.Normal := inferInstance
  have hWnil : Group.IsNilpotent W := by
    refine Group.of_quotient_center_nilpotent (IsPGroup.isNilpotent (p := p) fun c => ?_)
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨k, hk⟩ := hSp w w.2.1
    obtain ⟨j, r, hr, hjr⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (orderOf_pos ((w : G) ^ p ^ k)).ne' p hp.out.ne_one
    refine ⟨k + j, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_center_iff]
    have h1 : (w : G) ^ p ^ (k + j) ∈ coprimePart A p := by
      rw [pow_add, pow_mul]
      refine ⟨pow_mem hk _, ?_⟩
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) ⟨r, hjr⟩, hjr,
        Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
      exact ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hr).symm
    intro g
    refine Subtype.ext ?_
    change (g : G) * ((w ^ p ^ (k + j) : W) : G) = ((w ^ p ^ (k + j) : W) : G) * g
    rw [SubmonoidClass.coe_pow]
    exact (g.2.2 _ h1).symm
  refine le_fittingSubgroup W ⟨s.2, fun v hv => ?_⟩
  have h1 := coe_conjAction s (Additive.ofMul (⟨v, hv⟩ : coprimePart A p))
  rw [hs] at h1
  have h2 : (s : G) * v * (s : G)⁻¹ = v := h1.symm
  exact (mul_inv_eq_iff_eq_mul.mp h2).symm

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimePart
