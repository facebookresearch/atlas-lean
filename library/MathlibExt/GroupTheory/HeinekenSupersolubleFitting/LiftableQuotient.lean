/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CentralQuotient
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SylowAction
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.FullPreimageAction

/-!
# The quotient actions induced by automorphisms of a full preimage
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
/-- Only the image of this homomorphism is classified by the Sylow-five bound for `MulAut P`. -/
def descend : MulAut P →* MulAut PQ where
  toFun e := QuotientGroup.congr (center P) (center P) e (map_center_eq e)
  map_one' := MulEquiv.ext fun z => by obtain ⟨x,
    rfl⟩ := QuotientGroup.mk'_surjective (center P) z; rfl
  map_mul' a b := MulEquiv.ext fun z => by obtain ⟨x,
        rfl⟩ := QuotientGroup.mk'_surjective (center P) z; rfl

private theorem cen_zero (p : P) (h : p ∈ center P) : abCoords p = 1 := by
  rw [center_P] at h; obtain ⟨v, rfl⟩ := h
  change (Multiplicative.ofAdd (0, red (central v.toAdd)) : Multiplicative (F × F)) = 1
  rw [red_central]; rfl

/-- Projecting an automorphism of `P × C` along either central complement induces a genuine
automorphism of `P` with the same map on the central quotient. -/
theorem projected_exact {C : Type*} [CommGroup C] (a : MulAut (P × C)) :
    ∃ f : MulAut P, (∀ x : P × C, toPQ (a x).1 = descend f (toPQ x.1)) ∧ ∀ p,
      f p = (a (p, 1)).1 := by
  let r := MonoidHom.fst P C
  let f := r.comp (a.toMonoidHom.comp (MonoidHom.inl P C))
  have hz (u : C) : (a (1, u)).1 ∈ center P := by
    have h : (1, u) ∈ center (P × C) := by rw [Subgroup.center_prod]; exact ⟨(center P).one_mem,
      mem_center_iff.mpr (fun t => mul_comm t u)⟩
    have ha : a (1, u) ∈ center (P × C) := (characteristic_iff_le_comap.mp inferInstance a) h
    rw [Subgroup.center_prod] at ha; exact ha.1
  have split (p : P) (u : C) : (a (p, u)).1 = f p * (a (1, u)).1 := by
    have he := congrArg Prod.fst (map_mul a (p, (1 : C)) (1, u))
    change (a (p, u)).1 = (a (p, 1) * a (1, u)).1
    simpa only [Prod.mk_mul_mk, mul_one, one_mul] using he
  have sur (p : P) : ∃ v ∈ f.range, abCoords v = abCoords p := by
    obtain ⟨⟨w, u⟩, he⟩ := a.surjective (p, 1)
    refine ⟨f w, ⟨w, rfl⟩, ?_⟩
    have hh := congrArg Prod.fst he
    change (a (w, u)).1 = p at hh
    rw [← hh, split, map_mul, cen_zero _ (hz u), mul_one]
  obtain ⟨v, hv, he⟩ := sur b
  obtain ⟨w, hw, he'⟩ := sur c
  have hb : (v.b, red v.t) = (2, 0) := congrArg Multiplicative.toAdd he
  have hc : (w.b, red w.t) = (0, 1) := congrArg Multiplicative.toAdd he'
  have hf := MonoidHom.range_eq_top.mp (normalized_generate (Prod.mk.inj hb).2 (Prod.mk.inj hb).1
    (Prod.mk.inj hc).2 _ hv hw)
  let e := MulEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
  refine ⟨e, ?_, fun _ => rfl⟩
  rintro ⟨p, u⟩
  change toPQ (a (p, u)).1 = toPQ (f p)
  rw [split, map_mul, show toPQ (a (1, u)).1 = 1 from (QuotientGroup.eq_one_iff _).mpr (hz u),
    mul_one]

/-- An automorphism of `P × C` for abelian `C` induces on the central quotient the action of an
automorphism of `P`. -/
theorem projected_aut {C : Type*} [CommGroup C] (a : MulAut (P × C)) :
    ∃ f : MulAut P, ∀ x : P × C, toPQ (a x).1 = descend f (toPQ x.1) := by
  obtain ⟨f, hf, _⟩ := projected_exact a
  exact ⟨f, hf⟩

private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Every five-subgroup of liftable quotient automorphisms has order at most five. -/
theorem liftable_five_small (S : Subgroup (MulAut PQ)) (hs : IsPGroup 5 S) (hl :
    S ≤ descend.range) :
    Nat.card S ≤ 5 := by
  have hT := hs.of_equiv (subgroupOfEquivOfLe hl).symm
  obtain ⟨T, hT'⟩ := hT.exists_le_sylow
  let f := descend.rangeRestrict
  obtain ⟨V, hV⟩ := Sylow.mapSurjective_surjective (p := 5) (f :=
    f) descend.rangeRestrict_surjective T
  have hf := congrArg Sylow.toSubgroup hV
  change V.toSubgroup.map f = T.toSubgroup at hf
  have hc := card_le_of_le hT'
  rw [Nat.card_congr (subgroupOfEquivOfLe hl).toEquiv, ← hf] at hc
  exact hc.trans ((Nat.card_le_card_of_surjective (f.subgroupMap V.toSubgroup)
    (f.subgroupMap_surjective _)).trans (five_subgroup_card_le V.toSubgroup V.isPGroup))

end HeinekenWitness.Key
