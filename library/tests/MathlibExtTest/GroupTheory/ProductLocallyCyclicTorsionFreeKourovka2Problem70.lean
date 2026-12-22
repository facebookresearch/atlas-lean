/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Tests for products of two locally cyclic torsion-free groups

We apply the theorem to the non-abelian Klein bottle group `ℤ ⋊ ℤ`, factorized in both orders as
the product of its normal factor `ℤ ⋊ 1` and its non-normal factor `1 ⋊ ℤ`, and derive the
corollary that `B` contains a non-trivial normal subgroup when `A` contains none.
-/

open MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70Wanted

namespace MathlibExtTest.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70

/-- Corollary: if no non-trivial normal subgroup of `G` lies in `A`, then one lies in `B`. -/
private theorem exists_normal_le_right {G : Type} [Group G] [Nontrivial G] {A B : Subgroup G}
    (hAlc : IsLocallyCyclicSubgroup A) (hAtf : IsTorsionFreeSubgroup A)
    (hBlc : IsLocallyCyclicSubgroup B) (hBtf : IsTorsionFreeSubgroup B)
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hA : ∀ N : Subgroup G, N.Normal → N ≤ A → N = ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≤ B := by
  obtain ⟨N, hN, hN0, hle | hle⟩ :=
    productLocallyCyclicHasNormalSubgroup_holds G A B hAlc hAtf hBlc hBtf hfac
  · exact absurd (hA N hN hle) hN0
  · exact ⟨N, hN, hN0, hle⟩

/-- The image of a homomorphism from `ℤ` is locally cyclic. -/
private theorem isLocallyCyclic_range {H : Type} [Group H] (f : Multiplicative ℤ →* H) :
    IsLocallyCyclicSubgroup f.range := by
  have key : ∀ a : Multiplicative ℤ, f a ∈ Subgroup.zpowers (f (Multiplicative.ofAdd 1)) :=
    fun a => Subgroup.mem_zpowers_iff.mpr
      ⟨Multiplicative.toAdd a, by rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact ⟨f (Multiplicative.ofAdd 1), ⟨_, rfl⟩, key a, key b⟩

/-- The image of an injective homomorphism from `ℤ` is torsion-free. -/
private theorem isTorsionFree_range {H : Type} [Group H] (f : Multiplicative ℤ →* H)
    (hf : Function.Injective f) : IsTorsionFreeSubgroup f.range := by
  rintro _ ⟨a, rfl⟩ ha hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [← map_pow, ← map_one f] at hpow
  have h := congrArg Multiplicative.toAdd (hf hpow)
  rw [toAdd_pow, toAdd_one, smul_eq_zero] at h
  rcases h with h | h
  · omega
  · exact ha (by rw [show a = 1 from h, map_one])

/-- The action of `ℤ` on `ℤ` by negation. -/
private abbrev neg : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))

/-- The fundamental group of the Klein bottle, `ℤ ⋊ ℤ`, a non-abelian group. -/
private abbrev K := Multiplicative ℤ ⋊[neg] Multiplicative ℤ

/-- The normal factor `ℤ ⋊ 1` of `K`. -/
private abbrev X : Subgroup K := (SemidirectProduct.inl : Multiplicative ℤ →* K).range

/-- The non-normal factor `1 ⋊ ℤ` of `K`. -/
private abbrev Y : Subgroup K := (SemidirectProduct.inr : Multiplicative ℤ →* K).range

private theorem K_nontrivial : Nontrivial K :=
  nontrivial_of_ne (SemidirectProduct.inl (Multiplicative.ofAdd 1)) 1 fun h => by
    have := congrArg SemidirectProduct.left h
    simp at this

-- `K` is non-abelian: the two factors do not commute, and `Y` is not normal.
example : (SemidirectProduct.inr (Multiplicative.ofAdd 1) : K) *
    SemidirectProduct.inl (Multiplicative.ofAdd 1) ≠
    SemidirectProduct.inl (Multiplicative.ofAdd 1) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  intro h
  have := congrArg (fun g : K => Multiplicative.toAdd g.left) h
  simp at this

example : ¬ Y.Normal := by
  intro h
  obtain ⟨b, hb⟩ := h.conj_mem _ ⟨Multiplicative.ofAdd 1, rfl⟩
    (SemidirectProduct.inl (Multiplicative.ofAdd 1))
  have := congrArg (fun g : K => Multiplicative.toAdd g.left) hb
  simp at this

-- The theorem applied to `K = X Y`, where the normal subgroup can be taken in the first factor.
example : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ (N ≤ X ∨ N ≤ Y) := by
  have := K_nontrivial
  exact productLocallyCyclicHasNormalSubgroup_holds K X Y (isLocallyCyclic_range _)
    (isTorsionFree_range _ SemidirectProduct.inl_injective) (isLocallyCyclic_range _)
    (isTorsionFree_range _ SemidirectProduct.inr_injective)
    fun g => ⟨_, ⟨g.left, rfl⟩, _, ⟨g.right, rfl⟩,
      (SemidirectProduct.inl_left_mul_inr_right g).symm⟩

-- The theorem applied to `K = Y X`, where the normal subgroup can be taken in the second factor.
example : ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ (N ≤ Y ∨ N ≤ X) := by
  have := K_nontrivial
  refine productLocallyCyclicHasNormalSubgroup_holds K Y X (isLocallyCyclic_range _)
    (isTorsionFree_range _ SemidirectProduct.inr_injective) (isLocallyCyclic_range _)
    (isTorsionFree_range _ SemidirectProduct.inl_injective) fun g => ?_
  refine ⟨_, ⟨g.right, rfl⟩, _, ⟨neg g.right⁻¹ g.left, rfl⟩, ?_⟩
  ext <;> simp

end MathlibExtTest.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70
