/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismFewFixedPointsPGroupKourovka10Problem68

open MathlibExt.GroupTheory.AutomorphismFewFixedPointsPGroupKourovka10Problem68Wanted

-- For a fixed `m`, one bound on the class serves all primes `p` and all groups with `p ^ m` fixed
-- points.
example (m : ℕ) : ∃ c : ℕ, ∀ p : ℕ, p.Prime → ∃ N : ℕ, ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → ∀ φ : MulAut G, orderOf φ = p → Nat.card {x : G // φ x = x} = p ^ m →
      ∃ H : Subgroup G, H.index ≤ N ∧ ∃ _ : Group.IsNilpotent H, Group.nilpotencyClass H ≤ c := by
  obtain ⟨f, g, h⟩ := boundedIndexBoundedClassSubgroup_holds
  refine ⟨g m, fun p hp => ⟨f p m, fun G _ _ hG φ hφ hfix => ?_⟩⟩
  obtain ⟨H, hi, hc⟩ := h p hp m G hG φ hφ hfix
  have hn := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hc
  refine ⟨H, hi, hn, ?_⟩
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
    ← Subgroup.map_subtype_inj, Subgroup.top_subtype_lowerCentralSeries, hc, Subgroup.map_bot]

-- For a fixed prime `p`, the bounds depend only on the number `n` of fixed points, which is always
-- a power of `p`.
example (p : ℕ) (hp : p.Prime) (n : ℕ) : ∃ N c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → ∀ φ : MulAut G, orderOf φ = p → Nat.card {x : G // φ x = x} = n →
      ∃ H : Subgroup G, H.index ≤ N ∧ H.lowerCentralSeries c = ⊥ := by
  have := Fact.mk hp
  obtain ⟨f, g, h⟩ := boundedIndexBoundedClassSubgroup_holds
  refine ⟨f p (Nat.log p n), g (Nat.log p n), fun G _ _ hG φ hφ hn => ?_⟩
  refine h p hp _ G hG φ hφ ?_
  let F : Subgroup G :=
    { carrier := {x | φ x = x}
      mul_mem' := fun {x y} (hx : φ x = x) (hy : φ y = y) => by
        change φ (x * y) = x * y
        rw [map_mul, hx, hy]
      one_mem' := map_one φ
      inv_mem' := fun {x} (hx : φ x = x) => by
        change φ x⁻¹ = x⁻¹
        rw [map_inv, hx] }
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup F)
  have hF : Nat.card {x : G // φ x = x} = p ^ m := hm
  rw [hF, ← hn, hF, Nat.log_pow hp.one_lt]

-- The hypotheses are satisfiable: exchanging the factors of a product of two groups of order two
-- has order two and two fixed points.
example : ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : MulAut G), IsPGroup 2 G ∧
    orderOf φ = 2 ∧ Nat.card {x : G // φ x = x} = 2 ^ 1 := by
  let C := Multiplicative (ZMod 2)
  refine ⟨C × C, inferInstance, inferInstance, MulEquiv.prodComm, ?_, ?_, ?_⟩
  · exact IsPGroup.of_card (n := 2) (by simp [C])
  · have := Fact.mk Nat.prime_two
    refine orderOf_eq_prime (MulEquiv.ext fun x => rfl) fun h => ?_
    have h1 := congrArg (fun φ : MulAut (C × C) => (φ (Multiplicative.ofAdd 1, 1)).1) h
    exact absurd h1 (by decide)
  · rw [Nat.card_eq_fintype_card]
    decide
