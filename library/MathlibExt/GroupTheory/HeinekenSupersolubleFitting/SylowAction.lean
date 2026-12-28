/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Fixed
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

/-!
# The Sylow five-subgroups of the automorphism group
-/

@[expose] public section

namespace HeinekenWitness

private instance instPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance instPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem center_card : Nat.card (Subgroup.center P) = 11 := by
  rw [← Subgroup.card_map_of_injective (K := Subgroup.center P)
    (f := (SemidirectProduct.inl : P →* H)) SemidirectProduct.inl_injective, center_image, card_N]

private instance instCyclicCenter : IsCyclic (Subgroup.center P) :=
    isCyclic_of_prime_card center_card

private theorem aut_center_card : Nat.card (MulAut (Subgroup.center P)) = 10 := by
  rw [IsCyclic.card_mulAut, center_card]; decide

private def onCenter := MulAut.characteristic (Subgroup.center P)

/-- Every five-subgroup of the automorphism group of `P` has order at most five. -/
theorem five_subgroup_card_le (S : Subgroup (MulAut P)) (hS : IsPGroup 5 S) : Nat.card S ≤ 5 := by
  let K := S ⊓ onCenter.ker
  have hKS : K ≤ S := inf_le_left
  have hK : IsPGroup 5 K := hS.of_injective (Subgroup.inclusion hKS)
    (Subgroup.inclusion_injective _)
  have hz : zP 1 ∈ Subgroup.center P := Subgroup.mem_center_iff.mpr (zP_comm 1)
  let z : Subgroup.center P := ⟨zP 1, hz⟩
  have hkbot := five_subgroup_fix_z K hK (fun g => by
    change (((onCenter g.val) z : Subgroup.center P) : P) = z.val
    exact congrArg Subtype.val (DFunLike.congr_fun (show onCenter g.val = 1 from g.property.2) z))
  let f := onCenter.comp S.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_one f).mpr (fun a ha => by
    apply Subtype.ext
    have hm : a.val ∈ K := ⟨a.property, ha⟩
    rwa [hkbot, Subgroup.mem_bot] at hm)
  have hd : Nat.card S ∣ 10 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, ← aut_center_card]
    exact f.range.card_subgroup_dvd_card
  have hcard := Nat.le_of_dvd (by decide : 0 < 10) hd
  obtain ⟨n, hn⟩ := hS.exists_card_eq
  rw [hn] at hcard ⊢
  by_cases h : n < 2
  · interval_cases n <;> decide
  · have hb : 5 ^ 2 ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem card_Q : Nat.card Q = 5 := by change Nat.card (ZMod 5) = 5; simp

private instance instPrimeCardQ : Fact (Nat.card Q).Prime := ⟨card_Q ▸ (by decide : Nat.Prime 5)⟩

private theorem faithful {f : Q →* MulAut P} (h : f ≠ 1) : Function.Injective f :=
  f.ker_eq_bot_iff.mp <| f.ker.eq_bot_or_eq_top_of_prime_card.resolve_right fun ht =>
    h (MonoidHom.ker_eq_top_iff.mp ht)

private theorem action_ne_one : action ≠ 1 := by
  intro h
  have hc := DFunLike.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) c
  exact (by decide : scale (Multiplicative.ofAdd 1) c ≠ c) hc

private theorem image_sylow (f : Q →* MulAut P) (hf : Function.Injective f) :
    ∃ S : Sylow 5 (MulAut P), f.range = S.toSubgroup := by
  have hq : IsPGroup 5 Q := IsPGroup.of_card (n := 1) (by rw [card_Q, pow_one])
  obtain ⟨S, hS⟩ := (hq.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  refine ⟨S, Subgroup.eq_of_le_of_card_ge hS ?_⟩
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, card_Q]
  exact five_subgroup_card_le _ S.isPGroup

/-- All nontrivial actions of the cyclic group of order five on `P` give isomorphic extensions. -/
theorem action_classification (f : Q →* MulAut P) (hf : f ≠ 1) : Nonempty ((P ⋊[f] Q) ≃* H) := by
  have h₁ := faithful hf
  have h₂ := faithful action_ne_one
  obtain ⟨S, hS⟩ := image_sylow f h₁
  obtain ⟨T, hT⟩ := image_sylow action h₂
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut P) S T
  have hr : f.range.map (MulAut.conj g).toMonoidHom = action.range := calc
    _ = (g • S).toSubgroup := by rw [hS]; rfl
    _ = action.range := hg ▸ hT.symm
  let p := (MonoidHom.ofInjective h₁).trans ((MulAut.conj g).subgroupMap f.range)
  let q := p.trans (MulEquiv.subgroupCongr hr)
  let e := q.trans (MonoidHom.ofInjective h₂).symm
  refine ⟨SemidirectProduct.congr g e (fun k => ?_)⟩
  have h : action (e k) = g * f k * g⁻¹ := MonoidHom.apply_ofInjective_symm h₂ (q k)
  exact ((eq_mul_inv_iff_mul_eq.mp h).symm : g * f k = action (e k) * g)

end HeinekenWitness
