/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.LiftableQuotient
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ExternalAction

/-!
# A five-group of operators acts through an abelian group on a stabilized quotient factor
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped IsMulCommutative commutatorElement Pointwise

/-- The homomorphism sending a full-preimage automorphism to its induced action on `PQ`. -/
noncomputable def induced {C : Type*} [CommGroup C] : MulAut (P × C) →* MulAut PQ where
  toFun a := descend (projected_aut a).choose
  map_one' := MulEquiv.ext (fun z => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact ((projected_aut (1 : MulAut (P × C))).choose_spec (x, 1)).symm)
  map_mul' a b := MulEquiv.ext (fun z => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    change descend _ (toPQ x) = descend _ (descend _ (toPQ x))
    rw [← (projected_aut (a * b)).choose_spec (x, 1), ← (projected_aut b).choose_spec (x, 1)]
    exact (projected_aut a).choose_spec (b (x, 1)))

private instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem action_commutes {C Q : Type*} [CommGroup C] [Group Q] (hp : IsPGroup 5 Q)
    (a : Q →* MulAut (P × C)) (x : Q) (hx : x ∈ R Q) (y : P × C) : toPQ (a x y).1 = toPQ y.1 := by
  let f := induced.comp a
  have h₁ := hp.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hle : f.range ≤ descend.range := by
    rintro _ ⟨v, rfl⟩; exact ⟨(projected_aut (a v)).choose, rfl⟩
  have hbound := liftable_five_small f.range h₁ hle
  have hdiv : Nat.card f.range ∣ 5 := by
    rcases h₁.card_eq_or_dvd with h | h
    · rw [h]; exact one_dvd _
    · have hpos : 0 < Nat.card f.range := Nat.card_pos
      exact le_antisymm hbound (Nat.le_of_dvd hpos h) ▸ dvd_rfl
  have instCyc : IsCyclic f.range := isCyclic_of_card_dvd_prime hdiv
  have he := (Group.Abelianization.commutator_le_ker f.rangeRestrict) hx
  have hg : f x = 1 := congrArg Subtype.val (show f.rangeRestrict x = 1 from he)
  exact ((projected_aut (a x)).choose_spec y).trans (DFunLike.congr_fun hg (toPQ y.1))

private theorem comm_block {G : Type*} [Group G] {Q D Z U : Subgroup G} (hQ : IsPGroup 5 Q)
    (hn : Q ≤ normalizer D) (e : D ≃* P × U) (hu : Elementary U) (hz : innerCenter D = Z) :
    ⁅(R Q).map Q.subtype, D⁆ ≤ Z := by
  have habU : IsMulCommutative U := ⟨⟨fun u v => Subtype.ext (hu.1 _ u.property _ v.property).eq⟩⟩
  let b := D.normalizerMonoidHom.comp (inclusion hn)
  let a := (MulAut.congr e).toMonoidHom.comp b
  apply commutator_le.mpr
  rintro _ ⟨x, hx, rfl⟩ d hd
  let v : D := ⟨d, hd⟩
  have h := action_commutes hQ a x hx (e v)
  change toPQ (e (b x (e.symm (e v)))).1 = toPQ (e v).1 at h
  rw [e.symm_apply_apply] at h
  have hp : (e (b x v)).1 * ((e v).1)⁻¹ ∈ center P := (QuotientGroup.eq_one_iff _).mp (by
    change toPQ (_ * _) = 1; rw [map_mul, map_inv, h, mul_inv_cancel])
  have he : e (b x v * v⁻¹) ∈ center (P × U) := by
    rw [Subgroup.center_prod, map_mul, map_inv]; exact ⟨hp,
      mem_center_iff.mpr (fun z => mul_comm z _)⟩
  have hc : b x v * v⁻¹ ∈ center D := mem_center_iff.mpr (fun z =>
    e.injective ((map_mul e _ _).trans ((mem_center_iff.mp he (e z)).trans (map_mul e _ _).symm)))
  rw [← hz]
  exact ⟨(b x v * v⁻¹).property, mem_centralizer_iff.mpr (fun w hw =>
    congrArg Subtype.val (mem_center_iff.mp hc ⟨w, hw⟩))⟩

/-- For a five-group stabilizing every full preimage, its derived subgroup acts trivially modulo
their common center. -/
theorem comm_of_stable {G : Type*} [Group G] {Q Z S : Subgroup G} [Z.Normal] (hQ : IsPGroup 5 Q)
    (h : StableFull Z Q S) : ⁅(R Q).map Q.subtype, S⁆ ≤ Z := by
  induction h with
  | start => exact commutator_le_right _ _
  | add _ hz e hu hn _ ih => exact join_mod_normal (comm_block hQ hn e.some hu hz) ih

end HeinekenWitness.Key
